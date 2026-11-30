/-
  pull-fixtures: replay Blueshift's generated terms vectors through this model's codec.

  `fixtures/terms.jsonl` is the stdout of `tests/src/bin/vectors.rs` at
  448b96502a7a76e81ea71f01ddb4c1e4c6a7f99f (MIT, fixtures/LICENSE).
  Each line is `{"bytes":"<hex>","valid":<bool>}`. For every line the model's
  `decode` agrees with `valid`, and when the line is valid `encode (decode b) = b`.

  Run from the repository root: `lake exe pull-fixtures [path]`
-/
import PullModel

open Pull

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def parseHex (s : String) : Option (List Nat) :=
  let rec go : List Char → Option (List Nat)
    | [] => some []
    | [c] => none
    | c1 :: c2 :: rest => do
      let hi ← hexVal c1
      let lo ← hexVal c2
      let tail ← go rest
      pure ((hi * 16 + lo) :: tail)
  go s.toList

def unhex (bs : List Nat) : String :=
  let digit : Nat → Char
    | n => if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + (n - 10))
  String.ofList (bs.flatMap fun b => [digit (b / 16), digit (b % 16)])

/-- Pull `bytes` and `valid` out of one generator line. The generator prints
`{"bytes":"<hex>","valid":true}` or `"valid":false`, nothing else. -/
def parseLine (s : String) : Option (List Nat × Bool) := do
  let chars := s.toList
  let head := "{\"bytes\":\"".toList
  if !head.isPrefixOf chars then none else
    let rest := chars.drop head.length
    let hexChars := rest.takeWhile (· ≠ '"')
    let bytes ← parseHex (String.ofList hexChars)
    let valid := "\"valid\":true}".toList.isSuffixOf chars
    some (bytes, valid)

def checkLine (s : String) : Except String Bool := do
  let some (bytes, valid) := parseLine s | throw "unparsed line"
  match decode bytes with
  | .ok t =>
    if !valid then throw "model accepted a vector the program rejects"
    if encode t ≠ bytes then throw "re-encode differs"
    pure true
  | .error _ =>
    if valid then throw "model rejected a vector the program accepts"
    pure true

def main (args : List String) : IO UInt32 := do
  let path := args.head?.getD "fixtures/terms.jsonl"
  let text ← IO.FS.readFile path
  let mut n := 0
  let mut ok := 0
  let mut bad := 0
  for line in text.splitOn "\n" do
    if line.isEmpty then continue
    n := n + 1
    match checkLine line with
    | .ok _ => ok := ok + 1
    | .error e =>
      bad := bad + 1
      if bad ≤ 5 then IO.eprintln s!"FAIL line {n}: {e}"
  IO.println s!"pull-fixtures: {ok}/{n} PASS, {bad} FAIL"
  if bad = 0 && n = 2000 then
    pure 0
  else
    pure 1
