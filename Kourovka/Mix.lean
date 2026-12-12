import Kourovka.Setup

/-! Combine two choices of inputs modulo the next term of the derived
series. -/

namespace K2198
universe u
variable {G : Type u} [Group G]
open Subgroup
open scoped BigOperators

variable {w : Word}
def Good (H : Subgroup G) (k : Idx w → ℕ) (x : Idx w → G) : Prop := Fits k x ∧ ev w x ∉ H
def Near (n : ℕ) (x y : G) := x⁻¹ * y ∈ D G (n+1)
theorem near_self (n : ℕ) (x : G) : Near n x x := by
  unfold Near; rw [inv_mul_cancel]; exact one_mem _
theorem Near.sym {n : ℕ} {x y : G} (h : Near n x y) : Near n y x := by
  simpa [Near] using (D G (n+1)).inv_mem h
theorem Near.trans {n : ℕ} {x y z : G} (h : Near n x y) (h' : Near n y z) : Near n x z := by
  simpa [Near,mul_assoc] using (D G (n+1)).mul_mem h h'
theorem near_swap {n : ℕ} {x y : G} (hx : x ∈ D G n) (hy : y ∈ D G n) :
    Near n (x*y) (y*x) := by
  simpa [Near,cp,mul_assoc] using cpD hy hx

theorem change_good {H : Subgroup G} {k : Idx w → ℕ} {x : Idx w → G} (hx : Good H k x)
    (s : Finset (Idx w)) (i : Idx w) (_hi : i ∈ s)
    (hm : ∀ j ∈ s, k j ≤ k i) (b : G) (hb : b ∈ D G (k i)) :
    ∃ y, Good H k y ∧ (Near (k i) (x i*b) (y i) ∨ Near (k i) b (y i)) ∧
      ∀ j ∈ s, j ≠ i → Near (k j) (x j) (y j) := by
  classical
  let z := Function.update x i b
  let y := Function.update x i (x i * b)
  have fy : Fits k y := by
    intro j; by_cases h : j = i
    · subst j; simpa [y] using (D G (k i)).mul_mem (hx.1 i) hb
    · simpa [y,h] using hx.1 j
  by_cases e : ev w y ∈ H
  · let R := D G (k i)
    letI : R.Normal := derivedSeries_normal G (k i)
    obtain ⟨t,ht,eq⟩ := change_one R w x y z i
      (fun j => by rw [normalizer_eq_top]; trivial) (hx.1 i)
      (by simp [y,z]) (fun j hj => ⟨Function.update_of_ne hj _ _,Function.update_of_ne hj _ _⟩)
    refine ⟨fun j => cj (z j) (t j),⟨?_,?_⟩,Or.inr ?_,?_⟩
    · intro j; apply cjD
      by_cases h : j = i
      · subst j; simpa [z] using hb
      · simpa [z,h] using hx.1 j
    · intro h; apply hx.2
      rw [eq] at e
      exact (H.mul_mem_cancel_right h).mp e
    · simp only [z,Function.update_self]
      simpa [Near,cp,cj,mul_assoc] using cpD hb (ht i)
    · intro j hj h
      simp only [z,Function.update_of_ne h]
      simpa [Near,cp,cj,mul_assoc] using cpD (hx.1 j) (Dmono (hm j hj) (ht j))
  · refine ⟨y, ⟨fy,e⟩,Or.inl ?_,?_⟩
    · simp only [y,Function.update_self]; exact near_self _ _
    · intro j _ hj; simp only [y,Function.update_of_ne hj]; exact near_self _ _

theorem combine_near (s : Finset (Idx w)) (k l : Idx w → ℕ) (H J : Subgroup G)
    (hs : ∀ j ∈ s, k j = l j)
    (low : ∀ j ∈ s, U G w (up k j (k j+1)) ≤ H ∨ U G w (up l j (l j+1)) ≤ J)
    (x y : Idx w → G) (hx : Good H k x) (hy : Good J l y)
    (near : ∀ i ∈ s, Near (k i) (x i) (y i)) :
    ∃ a b, Good H k a ∧ Good J l b ∧ ∀ j ∈ s, a j = b j := by
  classical
  let p := fun i => U G w (up k i (k i+1)) ≤ H
  let a := fun i => if i ∈ s ∧ p i then y i else x i
  let b := fun i => if i ∈ s ∧ ¬p i then x i else y i
  have ha : Fits k a := by
    intro j; unfold a; split
    · next h => rw [hs j h.1]; exact hy.1 j
    · exact hx.1 j
  have hb : Fits l b := by
    intro j; unfold b; split
    · next h => rw [← hs j h.1]; exact hx.1 j
    · exact hy.1 j
  have ea (i) (e : x i ≠ a i) : i ∈ s ∧ p i ∧ a i = y i := by
    unfold a at *; split at e
    · next h => exact ⟨h.1,h.2,if_pos h⟩
    · contradiction
  have eb (i) (e : y i ≠ b i) : i ∈ s ∧ ¬p i ∧ b i = x i := by
    unfold b at *; split at e
    · next h => exact ⟨h.1,h.2,if_pos h⟩
    · contradiction
  refine ⟨a,b,⟨ha,?_⟩,⟨hb,?_⟩,?_⟩
  · intro h; apply hx.2
    have d := diff_all hx.1 ha (fun i => k i+1)
      (fun i e => by rw [(ea i e).2.2]; exact near i (ea i e).1)
      H (fun i e => (ea i e).2.1)
    simpa using H.mul_mem h (H.inv_mem d)
  · intro h; apply hy.2
    have d := diff_all hy.1 hb (fun i => l i+1)
      (fun i e => by dsimp only; rw [(eb i e).2.2, ← hs i (eb i e).1]; exact (near i (eb i e).1).sym)
      J (fun i e => (low i (eb i e).1).resolve_left (eb i e).2.1)
    simpa using J.mul_mem h (J.inv_mem d)
  · intro j hj; by_cases h : p j <;> simp [a,b,h,hj]

end K2198
