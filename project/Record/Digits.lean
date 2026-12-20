module

public import Record.Engine
public import Record.Transfer
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Tactic.GCongr

@[expose] public section

open Finset
namespace Record


theorem small {x : ℕ} (h : x ∈ D) : x < 55 := by
  have t : ∀ i ∈ ds, i < 55 := by decide
  exact t x (List.mem_toFinset.mp h)


theorem cyclic (a d : ℕ) (u : a % 55 ∈ D) (v : (a+d) % 55 ∈ D)
    (w : (a+2*d) % 55 ∈ D) (z : (a+3*d) % 55 ∈ D) : d % 55 = 0 := by
  have h : (ds.all (fun i => (List.range 55).all (fun j =>
      !(digit ((i+j)%55) && digit ((i+2*j)%55) && digit ((i+3*j)%55)) || j == 0))) = true := by
    decide +kernel
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h _ (List.mem_toFinset.mp u))
    _ (List.mem_range.mpr (Nat.mod_lt d (by decide)))
  have a1 : digit ((a%55+d%55)%55) = true := by
    rw [← Nat.add_mod]; exact List.contains_iff_mem.mpr (List.mem_toFinset.mp v)
  have a2 : digit ((a%55+2*(d%55))%55) = true := by
    rw [show (a%55+2*(d%55))%55 = (a+2*d)%55 by omega]
    exact List.contains_iff_mem.mpr (List.mem_toFinset.mp w)
  have a3 : digit ((a%55+3*(d%55))%55) = true := by
    rw [show (a%55+3*(d%55))%55 = (a+3*d)%55 by omega]
    exact List.contains_iff_mem.mpr (List.mem_toFinset.mp z)
  simpa only [a1,a2,a3,Bool.and_self,Bool.not_true,Bool.false_or,beq_iff_eq] using hh


theorem mem_kids {x y : ℕ} : y ∈ kids x ↔ y / 55 = x ∧ y % 55 ∈ D := by
  simp only [kids, mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have := small hi
    exact ⟨by omega, by rwa [show (55*x+i)%55 = i by omega]⟩
  · rintro ⟨e, h⟩
    exact ⟨_, h, by omega⟩

theorem step {n x : ℕ} : x ∈ words (n+1) ↔ x/55 ∈ words n ∧ x%55 ∈ D := by
  simp [words_succ, mem_biUnion, mem_kids]

theorem zero_mem (n : ℕ) : 0 ∈ words n := by
  induction n with
  | zero => simp [words_zero]
  | succ n ih => exact step.mpr ⟨ih, by decide⟩

theorem words_mono {m n : ℕ} (h : m ≤ n) : words m ⊆ words n := by
  induction m generalizing n with
  | zero => simpa [words_zero] using zero_mem n
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      intro x hx
      exact step.mpr ⟨ih (by omega) (step.mp hx).1, (step.mp hx).2⟩

theorem words_free (n : ℕ) : NoFour (words n) := by
  induction n with
  | zero =>
    intro a d ha hb _ _
    change a ∈ words 0 at ha
    change a+d ∈ words 0 at hb
    simp [words_zero] at ha hb
    omega
  | succ n ih =>
    intro a d ha hb hc hd
    obtain ⟨u,u'⟩ := step.mp ha
    obtain ⟨v,v'⟩ := step.mp hb
    obtain ⟨w,w'⟩ := step.mp hc
    obtain ⟨z,z'⟩ := step.mp hd
    have e := cyclic a d u' v' w' z'
    have h := ih (a/55) (d/55) u (by rwa [show a/55+d/55 = (a+d)/55 by omega])
      (by rwa [show a/55+2*(d/55) = (a+2*d)/55 by omega])
      (by rwa [show a/55+3*(d/55) = (a+3*d)/55 by omega])
    omega

theorem words_shrink {x n : ℕ} (h : x ∈ words (n+1)) (l : x < 55^n) : x ∈ words n := by
  induction n generalizing x with
  | zero => simp [words_zero]; simp at l; omega
  | succ n ih =>
    rw [pow_succ] at l
    exact step.mpr ⟨ih (step.mp h).1 (by omega), (step.mp h).2⟩

theorem kids_disj (s : Finset ℕ) : (s : Set ℕ).PairwiseDisjoint kids := by
  intro x _ y _ hxy
  exact disjoint_left.mpr fun _ h k => hxy ((mem_kids.mp h).1.symm.trans (mem_kids.mp k).1)

theorem words_card (n : ℕ) : (words n).card = 21^n := by
  induction n with
  | zero => simp [words_zero]
  | succ n ih =>
    rw [words_succ, card_biUnion (kids_disj _)]
    have hc (x : ℕ) : (kids x).card = 21 := by
      rw [kids, card_image_of_injective _ (fun i j e => by omega)]
      decide
    simp [hc, ih, pow_succ]

theorem sum_words (n : ℕ) (g : ℕ → ℝ) :
    ∑ y ∈ words (n+1), g y = ∑ x ∈ words n, ∑ i ∈ D, g (55*x+i) := by
  rw [words_succ, sum_biUnion (kids_disj _)]
  refine sum_congr rfl fun x _ => ?_
  rw [kids, sum_image (by intro i _ j _ e; exact Nat.add_left_cancel e)]

end Record
