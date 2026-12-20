module

public import Record.Engine
public import Record.Tests
public import Record.Estimate

@[expose] public section

open Finset
namespace Record


theorem finite_test {b : Bank} {l : List ℕ} {inside : Bool} {x y z v t code : ℕ}
    (h : scan (clean b x inside) 160 (low l (x%H) inside) code = true)
    (hx : x < M) (hy : valid b l y) (hz : valid b l z) (hv : valid b l v)
    (e1 : y+M = x+t) (e2 : z+2*M = x+2*t)
    (e3 : if inside then v+t = x+M else v+3*M = x+3*t) :
    t = M := by
  have hh := high_hit b hx hy.1 hz.1 hv.1 e1 e2 e3
  have hl := low_hit l (x:=x) (inside:=inside) (r:=t%H) (Nat.mod_lt _ (by decide)) hy.2 hz.2 hv.2
    (by unfold M H at *; omega) (by unfold M H at *; omega)
    (by cases inside <;> simp only [Bool.false_eq_true,ite_true,ite_false] at e3 ⊢ <;> unfold M H at * <;> omega)
  have hc := scan_sound h _ hl
  simp only [clean,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hc
  rcases hc with h0|⟨he,hp⟩
  · rw [h0] at hh
    simp at hh
  rw [hp,Nat.testBit_two_pow,decide_eq_true_eq] at hh
  unfold H M at *
  omega

theorem top_hit {x d : ℕ} (hx : x < M/3)
    (y : (x+d)/H%H ∈ pairs) (z : (x+2*d)/H%H ∈ pairs) (v : (x+3*d)/H%H ∈ pairs) :
    (upper x (d%H)).testBit (6*(d/H%H)) = true := by
  let k := d/H%H
  let r := d%H
  have hk : k < H := Nat.mod_lt _ (by decide)
  have hr : r < H := Nat.mod_lt _ (by decide)
  change (upper x r).testBit (6*k) = true
  rw [upper,Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_and]
  simp only [Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_shiftRight]
  refine ⟨by omega,⟨?_,?_⟩,?_⟩
  · rw [show 6*((x+r)/H)+6*k=6*((x+r)/H+k) by omega]
    apply pos_hit _ _ (by unfold M at hx; unfold H at *; omega)
    rw [show ((x+r)/H+k)%H = (x+d)/H%H by unfold r k H; omega]
    exact y
  · rw [show 3*((x+2*r)/H)+6*k=3*((x+2*r)/H+2*k) by omega]
    apply pos_hit _ _ (by unfold M at hx; unfold H at *; omega)
    rw [show ((x+2*r)/H+2*k)%H = (x+2*d)/H%H by unfold r k H; omega]
    exact z
  · rw [show 2*((x+3*r)/H)+6*k=2*((x+3*r)/H+3*k) by omega]
    apply pos_hit _ _ (by unfold M at hx; unfold H at *; omega)
    rw [show ((x+3*r)/H+3*k)%H = (x+3*d)/H%H by unfold r k H; omega]
    exact v

theorem no_tail {x d code : ℕ} (hx : x < M/3)
    (h : scan (fun r => upper x r == 0) 160 (low pairs (x%H) false) code = true)
    (hy : x+d ∈ words 96) (hz : x+2*d ∈ words 96) (hv : x+3*d ∈ words 96) : False := by
  obtain ⟨hy1,hy2⟩ := word_digits hy
  obtain ⟨hz1,hz2⟩ := word_digits hz
  obtain ⟨hv1,hv2⟩ := word_digits hv
  have hh := top_hit hx hy2 hz2 hv2
  have hl := low_hit pairs (x:=x) (r:=d%H) (inside:=false)
    (Nat.mod_lt _ (by decide)) hy1 hz1 hv1
    (by unfold H; omega) (by unfold H; omega)
    (by simp only [Bool.false_eq_true,ite_false]; unfold H; omega)
  have hc := beq_iff_eq.mp (scan_sound h _ hl)
  rw [hc] at hh
  simp at hh


def witness (b : Bank) (a : List Item) := model (extra a) b.deletions

theorem tests {a : List Item} {b : Bank} (h : checked b a = true) {x : ℕ}
    (hx : x ∈ extra a) :
    boundary b x = true ∧
    (∃ c, scan (clean b x false) 160 (low (residues a) (x%H) false) c = true) ∧
    (∃ c, scan (clean b x true) 160 (low (residues a) (x%H) true) c = true) ∧
    (∃ c, scan (fun r => upper x r == 0) 160 (low pairs (x%H) false) c = true) := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  have ht := List.all_eq_true.mp h i hi
  simp only [test,Bool.and_eq_true] at ht
  exact ⟨ht.1.1.1, ⟨_,ht.1.1.2⟩, ⟨_,ht.1.2⟩, ⟨_,ht.2⟩⟩

theorem info {a : List Item} {b : Bank} (h : checked b a = true) {x : ℕ}
    (hx : x ∈ extra a) :
    x < M/3 ∧ x ∉ words 96 ∧ x/H ∈ (b.get (x%H)).1 := by
  have hb := (tests h hx).1
  simp only [boundary,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    List.contains_iff_mem] at hb
  refine ⟨hb.1.1, fun hw => ?_,hb.2⟩
  obtain ⟨hl,hh⟩ := word_digits hw
  have xm : x/H < H := by have := hb.1.1; unfold M at this; unfold H; omega
  rw [Nat.mod_eq_of_lt xm] at hh
  rcases hb.1.2 with he | he
  · simp [(legal_iff _).mpr hl] at he
  · simp [(legal_iff _).mpr hh] at he

theorem member {a : List Item} {b : Bank} {x : ℕ} (h : x ∈ witness b a) :
    (x ∈ words 96 ∧ x ∉ b.deletions) ∨ x ∈ extra a := by
  simpa only [witness,model,mem_union,mem_sdiff,List.mem_toFinset] using h

theorem valid_of_mem {a : List Item} {b : Bank} (h : checked b a = true) {x : ℕ}
    (hx : x ∈ witness b a) (hm : x < M) : valid b (residues a) x := by
  rcases member hx with ⟨hw,hd⟩|he
  · obtain ⟨hl,hh⟩ := word_digits hw
    rw [Nat.mod_eq_of_lt (by unfold M at hm; unfold H; omega : x/H < H)] at hh
    exact ⟨⟨hm,.inr ⟨hl,hh,hd⟩⟩,List.mem_append.mpr (.inl hl)⟩
  exact ⟨⟨hm,.inl (info h he).2.2⟩,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,he,rfl⟩))⟩

theorem exclusion {a : List Item} {b : Bank} (h : checked b a = true) :
    NoFour (witness b a) := by
  intro x d hx hy hz hv
  change x ∈ witness b a at hx
  change x+d ∈ witness b a at hy
  change x+2*d ∈ witness b a at hz
  change x+3*d ∈ witness b a at hv
  by_cases hm : x+3*d < M
  · have vx := valid_of_mem h hx (by omega)
    have vy := valid_of_mem h hy (by omega)
    have vz := valid_of_mem h hz (by omega)
    have vv := valid_of_mem h hv hm
    rcases member hx with hx'|he
    · rcases member hy with hy'|he
      · rcases member hz with hz'|he
        · rcases member hv with hv'|he
          · exact words_free 96 x d hx'.1 hy'.1 hz'.1 hv'.1
          obtain ⟨_,hc⟩ := (tests h he).2.1
          have := finite_test (t:=M-d) hc hm vz vy vx (by omega) (by omega) (by simp; omega)
          omega
        obtain ⟨_,hc⟩ := (tests h he).2.2.1
        have := finite_test (t:=M-d) hc (by omega) vy vx vv (by omega) (by omega) (by simp; omega)
        omega
      obtain ⟨_,hc⟩ := (tests h he).2.2.1
      have := finite_test (t:=M+d) hc (by omega) vz vv vx (by omega) (by omega) (by simp; omega)
      omega
    obtain ⟨_,hc⟩ := (tests h he).2.1
    have := finite_test (t:=M+d) hc (by omega) vy vz vv (by omega) (by omega) (by simp; omega)
    omega
  have far (y : ℕ) (hy' : y ∈ witness b a) (hle : x+d ≤ y) : y ∈ words 96 := by
    rcases member hy' with hw|he
    · exact hw.1
    have := (info h he).1
    omega
  have y := far _ hy le_rfl
  have z := far _ hz (by omega)
  have v := far _ hv (by omega)
  rcases member hx with h0|he
  · exact words_free 96 x d h0.1 y z v
  obtain ⟨_,hc⟩ := (tests h he).2.2.2
  exact (no_tail (info h he).1 hc y z v).elim

end Record
