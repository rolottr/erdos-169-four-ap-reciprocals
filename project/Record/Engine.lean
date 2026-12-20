module

public import Record.Definitions
public import Mathlib.Data.Finset.Union

@[expose] public section

namespace Record

def ds : List ℕ := [0,1,2,4,5,9,10,11,14,16,17,18,21,24,30,37,39,41,42,45,47]

def D := ds.toFinset

def digit (a : ℕ) := ds.contains a

def kids (x : ℕ) : Finset ℕ := D.image (fun i => 55*x+i)

def words : ℕ → Finset ℕ
  | 0 => {0}
  | n+1 => (words n).biUnion kids

theorem words_zero : words 0 = {0} := by rw [words]
theorem words_succ (n : ℕ) : words (n+1) = (words n).biUnion kids := by rw [words]
attribute [irreducible] words

abbrev H : ℕ := 3025

abbrev M : ℕ := 9150625

def pairs : List ℕ := ds.flatMap fun i => ds.map fun j => 55*i+j

def pack (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | i::l => (2 ^ f i) ||| pack f l

def span4 (s b : ℕ) : ℕ := b ||| (b <<< s) ||| (b <<< (2*s)) ||| (b <<< (3*s))

def spanPos (l : List ℕ) (s : ℕ) : ℕ := span4 (s*H) (pack (fun i => s*i) l)

def spanNeg (l : List ℕ) : ℕ := span4 (6*H) (pack (fun i => 6*(H-i)) l)

inductive Bank where
  | nil
  | node (left : Bank) (key : ℕ) (ins rem : List ℕ) (right : Bank)

def Bank.get (r : ℕ) : Bank → List ℕ × List ℕ
  | .nil => ([],[])
  | .node a k i d b => if r < k then a.get r else if r = k then (i,d) else b.get r

def Bank.deletions : Bank → List ℕ
  | .nil => []
  | .node a k _ d b => a.deletions ++ d.map (fun x => H*x+k) ++ b.deletions

def legal (r : ℕ) := (pack id pairs >>> r) % 2 == 1

def col (bank : Bank) (f : ℕ → ℕ) (r : ℕ) :=
  let p := bank.get r
  pack f p.1 ||| (if legal r then pack f pairs ^^^ pack f p.2 else 0)

def present (bank : Bank) (x : ℕ) : Prop :=
  x < M ∧ (x/H ∈ (bank.get (x%H)).1 ∨
    (x%H ∈ pairs ∧ x/H ∈ pairs ∧ x ∉ bank.deletions))

def low (l : List ℕ) (u : ℕ) (inside : Bool) : ℕ :=
  ((spanPos l 6 >>> (6*u)) &&& (spanPos l 3 >>> (3*u)) &&&
   (if inside then spanNeg l >>> (6*(H-u)) else spanPos l 2 >>> (2*u))) % (2^(6*H))

def m1 (i : ℕ) := 6*(H+i)

def m2 (i : ℕ) := 3*(2*H+i)

def m3 (i : ℕ) := 2*(3*H+i)

def mn (i : ℕ) := 6*(2*H-i)

def high (bank : Bank) (x r : ℕ) (inside : Bool) : ℕ :=
  ((col bank m1 ((x+r)%H)) >>> (6*((x+r)/H))) &&&
  ((col bank m2 ((x+2*r)%H)) >>> (3*((x+2*r)/H))) &&&
  (if inside then (col bank mn ((x+M-r)%H)) >>> (6*(2*H-(x+M-r)/H))
   else (col bank m3 ((x+3*r)%H)) >>> (2*((x+3*r)/H)))

def upper (x r : ℕ) : ℕ :=
  ((spanPos pairs 6 >>> (6*((x+r)/H))) &&&
   (spanPos pairs 3 >>> (3*((x+2*r)/H))) &&&
   (spanPos pairs 2 >>> (2*((x+3*r)/H)))) % (2^(6*H))

def clean (bank : Bank) (x : ℕ) (inside : Bool) (r : ℕ) : Bool :=
  let v := high bank x r inside
  v == 0 || (r == 0 && v == 2^(6*H))

def scan (p : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, m, _ => m == 0
  | n+1, m, code =>
    if m == 0 then true else
      let r := code%4096
      p r && scan p n (m ^^^ (2^(6*r))) (code/4096)

structure Item where
  x : ℕ
  ends : ℕ
  mids : ℕ
  tail : ℕ

def boundary (bank : Bank) (x : ℕ) :=
  x < M/3 && (!(legal (x%H)) || !(legal (x/H))) &&
    (bank.get (x%H)).1.contains (x/H)

def test (bank : Bank) (l : List ℕ) (a : Item) :=
  boundary bank a.x &&
  scan (clean bank a.x false) 160 (low l (a.x%H) false) a.ends &&
  scan (clean bank a.x true) 160 (low l (a.x%H) true) a.mids &&
  scan (fun r => upper a.x r == 0) 160 (low pairs (a.x%H) false) a.tail

def valid (b : Bank) (l : List ℕ) (x : ℕ) : Prop := present b x ∧ x%H ∈ l

def extra (a : List Item) := a.map Item.x

def residues (a : List Item) := pairs ++ (extra a).map (·%H)

def checked (b : Bank) (a : List Item) := a.all (test b (residues a))

end Record
