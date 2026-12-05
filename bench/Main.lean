/-
Copyright (c) 2026 Paul Butcher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Json
import JsonDeriving
import Lean.Data.Json

/-!
Timings, kept as regression tracking rather than as a gate. Each case builds a document, reads
it and writes it back, and does the same with `Lean.Data.Json` on the same text, so that the
cost of what this library does differently stays visible.

Resident memory is reported alongside, for both libraries, because what reading costs in memory
is itself a limit on what can safely be read.
-/

namespace Bench

private def rounds : Nat := 3

/-- How long one measurement runs before stopping short of `rounds`, in ns. -/
private def budget : Nat := 1000000000

/--
The fastest of up to `rounds` runs of `work`, each on a fresh input from `prepare`, which is not
timed, and always at least one.

Two things have to be arranged for the number to mean anything, and both come of the work
being pure. Each round is handed its own input, because several rounds over one input let the
compiler do the work once and reuse it. And the result is looked at from inside the timed region,
by a branch deciding what to print, because a pure result that nothing observes until later is
computed later, which leaves the region measuring nothing at all. `prepare` answers an `Option`
for the same reason: branching on it is what makes the input exist before the clock starts.

`size` can be cheap: reaching the outermost constructor of a result forces the whole of the
call that produced it.
-/
private def best (prepare : Nat → Option α) (work : α → β) (size : β → Nat) :
    IO (Option (Nat × β)) := do
  let mut fastest := none
  let mut spent := 0
  for i in [0:rounds] do
    if budget ≤ spent then break
    match prepare i with
    | none => break
    | some input =>
      let start ← IO.monoNanosNow
      let value := work input
      if size value == 0 then IO.println "nothing was computed, so the timing means nothing"
      let elapsed := (← IO.monoNanosNow) - start
      spent := spent + elapsed
      if fastest.all (elapsed < ·.1) then fastest := some (elapsed, value)
  return fastest

private def ms (nanos : Nat) : String :=
  let tenths := (nanos + 50000) / 100000
  s!"{tenths / 10}.{tenths % 10}ms"

private def kilobytes (s : String) : String := s!"{s.utf8ByteSize / 1024}K"

private def statusBytes (key : String) : IO (Option Nat) := do
  let status : System.FilePath := "/proc/self/status"
  if !(← status.pathExists) then return none
  for line in (← IO.FS.readFile status).splitOn "\n" do
    if line.startsWith key then
      return ((line.drop key.length).trimAscii.takeWhile Char.isDigit |>.toNat?.map (· * 1024))
  return none

private def perSecond (bytes nanos : Nat) : String :=
  if nanos == 0 then "-" else
    let tenths := bytes * 10000000000 / nanos / 1048576
    s!"{tenths / 10}.{tenths % 10}"

private def pad (s : String) (width : Nat) : String := s.pushn ' ' (width - min width s.length)

/-! ## Documents -/

private def numbers (n : Nat) : String :=
  "[" ++ String.intercalate "," ((List.range n).map fun i =>
    match i % 4 with
    | 0 => toString i
    | 1 => s!"-{i}.25"
    | 2 => s!"{i}e17"
    | _ => s!"0.{i}") ++ "]"

private def wideObject (n : Nat) : String :=
  "{" ++ String.intercalate "," ((List.range n).map fun i => s!"\"key{i}\":\"value{i}\"") ++ "}"

private def strings (n : Nat) : String :=
  "[" ++ String.intercalate "," ((List.range n).map fun i =>
    s!"\"a string with \\\"quotes\\\", a tab \\t and a café {i}\"") ++ "]"

private def records (n : Nat) : String :=
  "[" ++ String.intercalate "," ((List.range n).map fun i =>
    "{\"id\":" ++ toString i ++ ",\"name\":\"row " ++ toString i ++
      "\",\"tags\":[\"a\",\"b\"],\"ok\":" ++ (if i % 2 == 0 then "true" else "false") ++
      ",\"score\":" ++ toString i ++ ".5}") ++ "]"

private def nested (n : Nat) : String := "".pushn '[' n ++ "1" ++ "".pushn ']' n

-- One number with a very long significand, which is where reading and writing a digit at a time
-- would each be quadratic. The limit is lifted, since the point is what the conversion costs.
private def longNumber (n : Nat) : String := "".pushn '7' n

/-! ## Codecs

Encoding and decoding are timed apart from the text, because a derived instance can do work that
neither parsing nor printing does and nothing else here would show it. `Lean.Data.Json` derives
its own instances for the same types, so the two are timed alike.
-/

structure Row where
  id : Nat
  name : String
  ok : Bool
deriving Json.ToJson, Json.FromJson, Lean.ToJson, Lean.FromJson

inductive Tree where
  | leaf (value : Nat)
  | node (children : Array Tree)
deriving Json.ToJson, Json.FromJson, Lean.ToJson, Lean.FromJson

private def rows (n : Nat) : Array Row :=
  (Array.range n).map fun i => { id := i, name := s!"row {i}", ok := i % 2 == 0 }

-- `seed` fills the leaves, so that each round has a tree of its own of the same shape.
private def tree (seed : Nat) : Nat → Tree
  | 0 => .leaf seed
  | n + 1 => .node #[tree seed n, tree seed n]

private def timed : Option (Nat × β) → String
  | some (t, _) => ms t
  | none => "-"

/-- One library's line for one value, encoded with `toJson` and decoded with `fromJson?`. -/
private def codecLine (fresh : Nat → Option α) (toJson : α → γ)
    (fromJson? : γ → Except ε α) (size : γ → Nat) : IO String := do
  let out ← best fresh toJson size
  let back ← best (fun i => (fresh i).map toJson) fromJson?
    (fun r => if r.toOption.isSome then 1 else 0)
  return s!"toJson {pad (timed out) 10}fromJson? {timed back}"

private def present : Json → Nat
  | .null => 0
  | _ => 1

private def corePresent : Lean.Json → Nat
  | .null => 0
  | _ => 1

private def codecs : IO Unit := do
  -- The record sets differ in size by one element, so that no two rounds can share the work.
  let freshRows (i : Nat) := let r := rows (20000 + i); if r.isEmpty then none else some r
  let freshTree (i : Nat) := match tree i 12 with | .leaf _ => none | t => some t
  let ours ← codecLine freshRows Json.toJson (Json.fromJson? (α := Array Row)) present
  let core ← codecLine freshRows Lean.toJson (Lean.fromJson? (α := Array Row)) corePresent
  IO.println s!"{pad "20,000 records" 22}lean-json  {ours}"
  IO.println s!"{pad "" 22}core       {core}"
  let ours ← codecLine freshTree Json.toJson (Json.fromJson? (α := Tree)) present
  let core ← codecLine freshTree Lean.toJson (Lean.fromJson? (α := Tree)) corePresent
  IO.println s!"{pad "a tree of 8,191" 22}lean-json  {ours}"
  IO.println s!"{pad "" 22}core       {core}"

/-! ## The run -/

private structure Case where
  name : String
  text : String
  cfg : Json.Config := {}
  /--
  Laying out a deeply nested value costs an indent per level, so its text is quadratic in the
  depth and there is nothing to learn from timing it.
  -/
  layout : Bool := true

/-- One case's line for one library. -/
private def libraryLine (c : Case) (parse : String → Except ε γ)
    (parseBytes : ByteArray → Except ε γ) (compress : γ → String) (pretty : γ → String) :
    IO String := do
  -- Trailing whitespace is text the grammar allows and the scanner skips, so these are the same
  -- document once per round, and an object of its own each time.
  let freshText (i : Nat) := let t := c.text.pushn ' ' i; if t.isEmpty then none else some t
  match ← best freshText parse (fun r => if r.toOption.isSome then 1 else 0) with
  | some (parseTime, .ok _) =>
    let freshValue (i : Nat) := (freshText i).bind fun t => (parse t).toOption
    let freshBytes (i : Nat) := (freshText i).map String.toUTF8
    let fromBytes ← best freshBytes parseBytes (fun r => if r.toOption.isSome then 1 else 0)
    let sizedTime (last : Bool) : Option (Nat × String) → String
      | some (t, s) => pad (ms t) 10 ++ (if last then kilobytes s else pad (kilobytes s) 8)
      | none => if last then "-" else pad "-" 18
    let compressed ← best freshValue compress String.utf8ByteSize
    let laidOut ← if c.layout then best freshValue pretty String.utf8ByteSize else pure none
    return s!"parse {pad (ms parseTime) 10}\
{pad (perSecond c.text.utf8ByteSize parseTime ++ " MB/s") 13}bytes {pad (timed fromBytes) 10}\
compress {sizedTime false compressed}pretty {if c.layout then sizedTime true laidOut else "-"}"
  | _ => return "refused"

private def report (c : Case) : IO Unit := do
  let ours ← libraryLine c (Json.parse · c.cfg) (Json.parseBytes · c.cfg) Json.compress
    (Json.pretty ·)
  -- `Lean.Data.Json` reads only strings, so bytes go through the same UTF-8 check first.
  let coreBytes (b : ByteArray) : Except String Lean.Json :=
    match String.fromUTF8? b with
    | some t => Lean.Json.parse t
    | none => .error "invalid UTF-8"
  let core ← libraryLine c Lean.Json.parse coreBytes Lean.Json.compress (Lean.Json.pretty ·)
  IO.println s!"{pad c.name 14}{pad (kilobytes c.text) 8}lean-json  {ours}"
  IO.println s!"{pad "" 22}core       {core}"

/--
What one byte of text costs while it is being read, for each library.

Two documents, because there are two things being paid for. A long string is nearly all text and
almost no value, so its figure is the scanner's. The records document is the other end, where most
of what is held is the value, which no scanner can do anything about.

The figure is the high water mark reached while reading, less what was resident before, and each
reading runs in a process of its own, because nothing lowers a high water mark.
-/
private def amplification (library document : String) : IO Unit := do
  let text ← match document with
    | "a long string" => pure ("[\"" ++ "".pushn 'a' 7000000 ++ "\"]")
    | "records" => pure (records 100000)
    | _ => throw (IO.userError s!"no document called {document}")
  let bytes := text.utf8ByteSize
  if bytes == 0 then throw (IO.userError "the document is empty")
  let before := (← statusBytes "VmRSS:").getD 0
  let read ← match library with
    | "lean-json" => pure ((Json.parse text).toOption.isSome)
    | "core" => pure ((Lean.Json.parse text).toOption.isSome)
    | _ => throw (IO.userError s!"no library called {library}")
  let after := (← statusBytes "VmHWM:").getD 0
  let label := s!"{pad document 16}{pad library 11}"
  if !read then
    IO.println s!"{label}refused"
  else if after ≤ before then
    IO.println s!"{label}reading it took nothing beyond what was already resident"
  else
    let tenths := (after - before) * 10 / bytes
    IO.println s!"{label}{bytes / 1048576}M of text took {(after - before) / 1048576}M of \
resident memory, about {tenths / 10}.{tenths % 10} bytes a character"

def main (args : List String) : IO Unit := do
  if let ["amplification", library, document] := args then
    return ← amplification library document
  IO.println "reading, each in a process of its own"
  for document in ["a long string", "records"] do
    for library in ["lean-json", "core"] do
      let out ← IO.Process.output
        { cmd := (← IO.appPath).toString, args := #["amplification", library, document] }
      if out.exitCode == 0 then IO.print out.stdout
      else IO.println s!"{pad document 16}{pad library 11}failed: {out.stderr.trimAscii}"
  IO.println s!"best of {rounds}"
  let cases : List Case := [
    { name := "numbers", text := numbers 40000 },
    { name := "wide object", text := wideObject 40000 },
    { name := "strings", text := strings 20000 },
    { name := "records", text := records 20000 },
    -- Past the default depth limit, so this one lifts it.
    { name := "nesting", text := nested 20000, cfg := { maxDepth := none }, layout := false },
    { name := "long number", text := longNumber 200000, cfg := { maxNumberDigits := none } }
  ]
  for c in cases do
    report c
  IO.println "codecs"
  codecs

end Bench

def main (args : List String) : IO Unit := Bench.main args
