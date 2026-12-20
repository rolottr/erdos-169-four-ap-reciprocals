module

public import Record.Engine
public import Record.Digits

@[expose] public section

namespace Record



theorem pair_iff (y : ℕ) : y ∈ pairs ↔ y / 55 ∈ D ∧ y % 55 ∈ D := by
  simp only [pairs, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩
    have e : j ∈ D := List.mem_toFinset.mpr hj
    have l := small e
    rw [show (55*i+j)/55 = i by omega, show (55*i+j)%55 = j by omega]
    exact ⟨List.mem_toFinset.mpr hi, e⟩
  · rintro ⟨a,b⟩
    exact ⟨_,List.mem_toFinset.mp a,_,List.mem_toFinset.mp b,by omega⟩

theorem word_digits {x : ℕ} (h : x ∈ words 96) :
    x % H ∈ pairs ∧ x / H % H ∈ pairs := by
  obtain ⟨h1, d0⟩ := step.mp h
  obtain ⟨h2, d1⟩ := step.mp h1
  obtain ⟨h3, d2⟩ := step.mp h2
  obtain ⟨_, d3⟩ := step.mp h3
  rw [pair_iff,pair_iff]
  unfold H
  exact ⟨⟨by rwa [show x%3025/55 = x/55%55 by omega],
    by rwa [show x%3025%55 = x%55 by omega]⟩,
    by rwa [show x/3025%3025/55 = x/55/55/55%55 by omega],
    by rwa [show x/3025%3025%55 = x/55/55%55 by omega]⟩


theorem pack_iff (f : ℕ → ℕ) (l : List ℕ) (k : ℕ) :
    (pack f l).testBit k = true ↔ ∃ i ∈ l, f i = k := by
  induction l with
  | nil => simp [pack]
  | cons i l ih =>
    rw [pack,Nat.testBit_or,Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, ih]
    simp


theorem span_hit {b i s z : ℕ} (h : b.testBit i = true)
    (e : z = i ∨ z = i+s ∨ z = i+2*s ∨ z = i+3*s) :
    (span4 s b).testBit z = true := by
  simp only [span4,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
    Bool.and_eq_true,decide_eq_true_eq]
  rcases e with rfl|rfl|rfl|rfl
  · exact .inl (.inl (.inl h))
  · exact .inl (.inl (.inr ⟨by omega,by simpa⟩))
  · exact .inl (.inr ⟨by omega,by simpa⟩)
  · exact .inr ⟨by omega,by simpa⟩


theorem pos_hit {l : List ℕ} (s z : ℕ) (hz : z < 4*H) (h : z%H ∈ l) :
    (spanPos l s).testBit (s*z) = true := by
  apply span_hit ((pack_iff _ _ _).mpr ⟨_,h,rfl⟩)
  have e : z=z%H ∨ z=z%H+H ∨ z=z%H+2*H ∨ z=z%H+3*H := by unfold H at *; omega
  rcases e with e|e|e|e
  · exact Or.inl (congrArg (s*·) e)
  · right; left; exact (congrArg (s*·) e).trans (by ring)
  · right; right; left; exact (congrArg (s*·) e).trans (by ring)
  · right; right; right; exact (congrArg (s*·) e).trans (by ring)

theorem neg_hit {l : List ℕ} {u r : ℕ} (hu : u < H) (hr : r < H)
    (h : (u+H-r)%H ∈ l) :
    (spanNeg l).testBit (6*(H-u)+6*r) = true := by
  apply span_hit ((pack_iff _ _ _).mpr ⟨_,h,rfl⟩)
  unfold H at *
  omega




theorem del_mem (bank : Bank) (r y : ℕ) (h : y ∈ (bank.get r).2) :
    H*y+r ∈ bank.deletions := by
  induction bank with
  | nil => simp [Bank.get] at h
  | node a k i d b ha hb =>
    simp only [Bank.deletions,List.mem_append]
    simp only [Bank.get] at h
    split at h
    · exact .inl (.inl (ha h))
    · split at h
      · subst r
        exact .inl (.inr (List.mem_map.mpr ⟨y,h,rfl⟩))
      · exact .inr (hb h)


theorem legal_iff (r : ℕ) : legal r = true ↔ r ∈ pairs := by
  have t := pack_iff id pairs r
  simp only [id_eq, exists_eq_right] at t
  rw [← t, ← Nat.add_zero r, ← Nat.testBit_shiftRight]
  simp only [legal,Nat.testBit_zero,beq_iff_eq,decide_eq_true_eq,Nat.add_zero]



theorem col_hit (bank : Bank) (f : ℕ → ℕ)
    (hf : ∀ i j, j < H → f i = f j → i = j)
    {x : ℕ} (hx : present bank x) :
    (col bank f (x%H)).testBit (f (x/H)) = true := by
  unfold col
  dsimp only
  rw [Nat.testBit_or,Bool.or_eq_true]
  obtain ⟨h, ha|⟨hl,hh,hd⟩⟩ := hx
  · exact .inl ((pack_iff _ _ _).mpr ⟨_,ha,rfl⟩)
  right
  rw [ite_eq_left ((legal_iff _).mpr hl),Nat.testBit_xor,
    (pack_iff _ _ _).mpr ⟨_,hh,rfl⟩]
  have no : (pack f (bank.get (x%H)).2).testBit (f (x/H)) = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    obtain ⟨i,hi,e⟩ := (pack_iff _ _ _).mp ht
    have eq := hf _ _ (by unfold M at h; unfold H; omega) e
    subst i
    apply hd
    simpa [Nat.div_add_mod] using del_mem bank (x%H) (x/H) hi
  rw [no]
  rfl

end Record
