module

public import Record.Potential

@[expose] public section

namespace Record
open Finset

def scale : ℕ := 100000000000000000000
def fw (x : ℕ) := scale / (x+1)
def fg (x : ℕ) := if x < 55 then 0 else
    (scale*55)/(34*(x+1)) + (scale*38555)/(102136*(x+1)^2) +
      (scale*2370755365)/(8495366072*(x+1)^3)

def total (g : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | i::l => g i + total g l

def evalW : ℕ → (ℕ → ℕ) → ℕ
  | 0,g => g 0
  | n+1,g => evalW n (fun x => total (fun i => g (55*x+i)) ds)

theorem total_cast (g : ℕ → ℕ) (l : List ℕ) (h : l.Nodup) :
    (total g l : ℝ) = ∑ i ∈ l.toFinset, (g i : ℝ) := by
  induction l with
  | nil => simp [total]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp h
    simp [total,ih hl,hi]

theorem total_ge (g : ℕ → ℕ) (l : List ℕ) :
    (∑ i ∈ l.toFinset, (g i : ℝ)) ≤ total g l := by
  induction l with
  | nil => simp [total]
  | cons i l ih =>
    rw [List.toFinset_cons,total,Nat.cast_add]
    by_cases h : i ∈ l.toFinset
    · rw [insert_eq_of_mem h]; exact ih.trans (le_add_of_nonneg_left (by positivity))
    rw [sum_insert h]; exact add_le_add (le_refl _) ih

theorem evalW_cast (n : ℕ) (g : ℕ → ℕ) :
    (evalW n g : ℝ) = ∑ i ∈ words n, (g i : ℝ) := by
  induction n generalizing g with
  | zero => simp [words_zero,evalW]
  | succ n ih =>
    rw [evalW, ih, sum_words]
    exact sum_congr rfl fun x _ => total_cast _ _ (by decide : ds.Nodup)

theorem quot (a b : ℕ) (h : 0 < b) :
    (↑(a / b) : ℝ) ≤ (a : ℝ)/b ∧ (a : ℝ)/b ≤ ↑(a / b) + 1 := by
  have hb : (0:ℝ) < b := by exact_mod_cast h
  constructor
  · rw [le_div_iff₀ hb]
    exact_mod_cast Nat.div_mul_le_self a b
  rw [div_le_iff₀ hb]
  have h' : a ≤ (a/b+1)*b := by
    have := Nat.mod_add_div a b
    have := Nat.mod_lt a h
    rw [Nat.add_mul,one_mul,Nat.mul_comm (a/b)]
    omega
  exact_mod_cast h'

theorem w_approx (x : ℕ) :
    (fw x : ℝ) ≤ scale*w x ∧ scale*w x ≤ (fw x : ℝ)+1 := by
  simpa only [fw,w,div_eq_mul_inv,Nat.cast_add,Nat.cast_one] using
    quot scale (x+1) (by omega)

theorem g_approx (x : ℕ) :
    (fg x : ℝ) ≤ scale*G x ∧ scale*G x ≤ (fg x : ℝ)+3 := by
  by_cases hx : x < 55
  · simp [G,fg,hx]
  have h1 := quot (scale*55) (34*(x+1)) (by positivity)
  have h2 := quot (scale*38555) (102136*(x+1)^2) (by positivity)
  have h3 := quot (scale*2370755365) (8495366072*(x+1)^3) (by positivity)
  have e : scale*G x =
      (↑(scale*55 : ℕ) : ℝ)/↑(34*(x+1) : ℕ) +
      (↑(scale*38555 : ℕ) : ℝ)/↑(102136*(x+1)^2 : ℕ) +
      (↑(scale*2370755365 : ℕ) : ℝ)/↑(8495366072*(x+1)^3 : ℕ) := by
    rw [G,ite_eq_right hx]
    unfold P A B C w
    push_cast
    simp only [div_eq_mul_inv,mul_inv,← inv_pow]
    ring
  rw [e,fg,ite_eq_right hx,Nat.cast_add,Nat.cast_add]
  exact ⟨add_le_add (add_le_add h1.1 h2.1) h3.1,
    (add_le_add (add_le_add h1.2 h2.2) h3.2).trans (le_of_eq (by ring))⟩

theorem fixed_estimate :
    (evalW 2 fw : ℝ) + evalW 3 fg - evalW 2 (fun x => fg x + 3) ≤
      scale * (∑ x ∈ words 2, F x) := by
  rw [evalW_cast,evalW_cast,evalW_cast]
  unfold F
  rw [sum_sub_distrib,sum_add_distrib,← sum_words,mul_sub,mul_add,mul_sum,mul_sum,mul_sum]
  exact sub_le_sub
    (add_le_add (sum_le_sum fun x _ => (w_approx x).1) (sum_le_sum fun x _ => (g_approx x).1))
    (sum_le_sum fun x _ => by push_cast; exact (g_approx x).2)

def model (adds dels : List ℕ) := (words 96 \ dels.toFinset) ∪ adds.toFinset

theorem estimate (adds dels : List ℕ) (ha : adds.Nodup)
    (hd : ∀ i ∈ adds, i ∉ words 96) :
    (evalW 2 fw : ℝ) + evalW 3 fg - evalW 2 (fun x => fg x+3) +
      total fw adds - total (fun x => fw x+1) dels ≤
    scale * (mass (model adds dels) + (21 : ℝ)^97*(3/55^96)) := by
  have h1 : (total fw adds : ℝ) ≤ scale * mass adds.toFinset := by
    rw [total_cast _ _ ha,mass,mul_sum]
    exact sum_le_sum fun x _ => (w_approx x).1
  have h2 : scale * mass dels.toFinset ≤ (total (fun x => fw x+1) dels : ℝ) := by
    refine le_trans ?_ (total_ge _ _)
    rw [mass,mul_sum]
    exact sum_le_sum fun x _ => by push_cast; exact (w_approx x).2
  have h3 : mass (words 96) ≤ mass (words 96 \ dels.toFinset) + mass dels.toFinset := by
    unfold mass
    have dd : Disjoint (words 96 \ dels.toFinset) dels.toFinset :=
      disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h'
    rw [← sum_union dd]
    apply sum_le_sum_of_subset_of_nonneg
    · intro x h
      by_cases hx : x ∈ dels.toFinset
      · exact mem_union_right _ hx
      exact mem_union_left _ (mem_sdiff.mpr ⟨h,hx⟩)
    · exact fun x _ _ => (w_pos x).le
  have dis : Disjoint (words 96 \ dels.toFinset) adds.toFinset :=
    disjoint_left.mpr fun i hi hi' => hd i (List.mem_toFinset.mp hi') (mem_sdiff.mp hi).1
  have eq : mass (model adds dels) =
      mass (words 96 \ dels.toFinset) + mass adds.toFinset := sum_union dis
  have hn : (0:ℝ) ≤ scale := Nat.cast_nonneg _
  have bound := fixed_estimate.trans
    (mul_le_mul_of_nonneg_left (telescope 96 (by decide)) hn)
  rw [eq]
  linarith only [bound,h1,h2,mul_le_mul_of_nonneg_left h3 hn]

end Record
