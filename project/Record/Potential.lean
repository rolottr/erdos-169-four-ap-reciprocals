module

public import Record.Digits
public import Mathlib.Tactic.LinearCombination

@[expose] public section

open Finset
namespace Record

noncomputable section

def A : ℝ := 55/34
def B : ℝ := 38555/102136
def C : ℝ := 2370755365/8495366072

def w (x : ℕ) : ℝ := ((x : ℝ)+1)⁻¹
def P (x : ℕ) : ℝ := A*w x + B*w x^2 + C*w x^3
def G (x : ℕ) : ℝ := if x < 55 then 0 else P x
def F (x : ℕ) : ℝ := w x + (∑ i ∈ D, G (55*x+i)) - G x

theorem signs : 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C := by norm_num [A, B, C]

theorem w_pos (x : ℕ) : 0 < w x := by unfold w; positivity

theorem G_bounds (x : ℕ) : 0 ≤ G x ∧ G x ≤ 3 * w x := by
  have hw := w_pos x
  have h : w x ≤ 1 := by
    unfold w
    exact inv_le_one_of_one_le₀ (by simp)
  have h2 : w x ^ 2 ≤ w x := by nlinarith
  have h3 : w x ^ 3 ≤ w x := by nlinarith [mul_le_mul_of_nonneg_left h2 hw.le]
  unfold G P A B C
  split
  · exact ⟨le_rfl, by positivity⟩
  · exact ⟨by positivity, by linarith⟩

theorem expansion (r t k : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t) (hk : 0 ≤ k)
    (e : t = r+k*r*t) :
    A*r + (A*k+B)*r^2 + (A*k^2+2*B*k+C)*r^3 ≤ A*t+B*t^2+C*t^3 := by
  obtain ⟨ha,hb,hc⟩ := signs
  have h1 : r ≤ t := by linarith [show 0 ≤ k*r*t by positivity]
  have h2 : r+k*r*r ≤ t := calc
    _ ≤ r+k*r*t := by gcongr
    _ = t := e.symm
  have h3 : r+k*r*(r+k*r*r) ≤ t := calc
    _ ≤ r+k*r*t := by gcongr
    _ = t := e.symm
  have hs : r^2+2*k*r^3 ≤ t^2 := calc
    _ ≤ (r+k*r*r)^2 := by nlinarith [sq_nonneg (k*r*r)]
    _ ≤ t^2 := by gcongr
  calc
    _ = A*(r+k*r*(r+k*r*r)) + B*(r^2+2*k*r^3) + C*r^3 := by ring
    _ ≤ _ := by gcongr

def dropD (i : ℕ) : ℝ := ((54-i : ℕ) : ℝ)

theorem one_child (x i : ℕ) (hi : i ∈ D) :
    A*(w x/55) + (A*dropD i+B)*(w x/55)^2 +
      (A*dropD i^2 + 2*B*dropD i + C)*(w x/55)^3 ≤ P (55*x+i) := by
  have hs := small hi
  unfold P
  apply expansion
  · exact div_nonneg (w_pos x).le (by norm_num)
  · exact (w_pos _).le
  · unfold dropD; positivity
  · unfold w dropD
    rw [Nat.cast_sub (by omega : i ≤ 54)]
    push_cast
    field_simp
    ring

theorem moments : (∑ i ∈ D, dropD i) = 701 ∧ (∑ i ∈ D, dropD i ^ 2) = 28371 := by
  unfold dropD
  have h : (∑ i ∈ D, (54-i)) = 701 ∧ (∑ i ∈ D, (54-i)^2) = 28371 := by decide +kernel
  constructor
  · exact_mod_cast h.1
  · exact_mod_cast h.2

theorem F_nonneg (x : ℕ) : 0 ≤ F x := by
  unfold F
  by_cases hx : x < 55
  · rw [show G x = 0 by simp [G,hx], sub_zero]
    exact add_nonneg (w_pos x).le (sum_nonneg fun _ _ => (G_bounds _).1)
  apply sub_nonneg.mpr
  have h := sum_le_sum (s:=D) (fun i hi => one_child x i hi)
  have e (i : ℕ) : G (55*x+i) = P (55*x+i) := ite_eq_right (by omega)
  simp_rw [e]
  rw [show G x = P x from ite_eq_right hx]
  refine le_trans ?_ (add_le_add_right h (w x))
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum]
  simp only [moments.1, moments.2, sum_const, show D.card = 21 by decide, nsmul_eq_mul]
  unfold P A B C
  norm_num
  exact le_of_eq (by ring)

theorem telescope (n : ℕ) (hn : 2 ≤ n) :
    (∑ x ∈ words 2, F x) ≤ mass (words n) + (21 : ℝ)^(n+1)*(3/55^n) := by
  have hd : words 2 ⊆ words n := words_mono hn
  have h := sum_le_sum_of_subset_of_nonneg (f:=F) hd (fun x _ _ => F_nonneg x)
  refine h.trans ?_
  unfold F
  rw [sum_sub_distrib, sum_add_distrib, ← sum_words, add_sub_assoc,
    ← sum_sdiff_eq_sub (words_mono (Nat.le_succ n))]
  apply add_le_add (le_refl _)
  let s := words (n+1) \ words n
  calc
    _ ≤ ∑ _x ∈ s, (3:ℝ)/55^n := by
      apply sum_le_sum
      intro x hx
      obtain ⟨hm,hm'⟩ := mem_sdiff.mp hx
      have hl : 55^n ≤ x := le_of_not_gt fun lt => hm' (words_shrink hm lt)
      refine (G_bounds x).2.trans ?_
      unfold w
      rw [← div_eq_mul_inv]
      have h' : (55:ℝ)^n ≤ x := by exact_mod_cast hl
      gcongr
      linarith
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have hcard : s.card ≤ 21^(n+1) := (card_le_card sdiff_subset).trans (words_card _).le
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

end
end Record
