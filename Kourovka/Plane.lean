import Kourovka.Simultaneous
import Mathlib.Tactic.Linarith

/-! Describe rational lines by linear forms and prove that a polynomial sequence covered by
finitely many lines lies in one line. -/

namespace K2198
universe u
variable {G : Type u} [Group G]
open Subgroup
open scoped BigOperators

abbrev V := ℚ × ℚ
abbrev Dir := Option ℚ
def cut : Dir → V →+ ℚ
  | none => AddMonoidHom.fst _ _
  | some r => { toFun := fun v => v.2 - r * v.1
                map_zero' := by simp
                map_add' := by intros; simp; ring }

theorem sep {l j : Dir} (e : l ≠ j) {v : V} (h : cut l v = 0) (g : cut j v = 0) :
    v = 0 := by
  obtain ⟨x,y⟩ := v
  cases l <;> cases j <;> simp [cut] at *
  · exact ⟨h,by simpa [h] using g⟩
  · exact ⟨g,by simpa [g] using h⟩
  · rename_i r s
    have hx : x = 0 := by
      apply (mul_eq_zero.mp (show (r-s)*x = 0 by rw [sub_mul]; linarith)).resolve_left
      exact sub_ne_zero.mpr e
    exact ⟨hx,by simpa [hx] using h⟩

/-- Polynomial sequences via iterated first differences, with no degree bound fixed. -/
inductive Poly : (ℕ → ℚ) → Prop
  | const (a : ℚ) : Poly (fun _ => a)
  | step {p} : Poly (fun i => p (i+1) - p i) → Poly p

theorem Poly.shift {p} (h : Poly p) : Poly (fun i => p (i+1)) := by
  induction h with
  | const a => exact .const _
  | step _ ih => exact .step ih

theorem Poly.add {p} (h : Poly p) : ∀ {q}, Poly q → Poly (fun i => p i + q i) := by
  induction h with
  | const a =>
    intro q hq
    cases hq with
    | const b => exact .const _
    | step hq => apply Poly.step; simpa using hq
  | @step p _ ih =>
    intro q hq
    apply Poly.step
    have hq' : Poly (fun i => q (i+1) - q i) := by
      cases hq with
      | const b => simpa using Poly.const 0
      | step hq => exact hq
    simpa only [add_sub_add_comm] using ih hq'

theorem Poly.sign {p} (h : Poly p) : (∀ i, p i = 0) ∨
    (∃ N, ∀ i ≥ N, 0 < p i) ∨ (∃ N, ∀ i ≥ N, p i < 0) := by
  induction h with
  | const a =>
    rcases lt_trichotomy a 0 with ha | ha | ha
    · exact .inr (.inr ⟨0,fun _ _ => ha⟩)
    · exact .inl (fun _ => ha)
    · exact .inr (.inl ⟨0,fun _ _ => ha⟩)
  | @step p _ ih =>
    rcases ih with hz | ⟨N,hN⟩ | ⟨N,hN⟩
    · have he (i : ℕ) : p i = p 0 := by
        induction i with
        | zero => rfl
        | succ i h => exact (sub_eq_zero.mp (hz i)).trans h
      rcases lt_trichotomy (p 0) 0 with ha | ha | ha
      · exact .inr (.inr ⟨0,fun i _ => by rwa [he]⟩)
      · exact .inl (fun i => (he i).trans ha)
      · exact .inr (.inl ⟨0,fun i _ => by rwa [he]⟩)
    · right
      by_cases ht : ∃ i ≥ N, 0 ≤ p i
      · obtain ⟨i,hi,h⟩ := ht
        left; refine ⟨i+1,fun j hj => ?_⟩
        induction hj with
        | refl => exact lt_of_le_of_lt h (sub_pos.mp (hN i hi))
        | @step j hj' h => exact h.trans (sub_pos.mp (hN j (le_trans (Nat.le.step hi) hj')))
      · right; push_neg at ht; exact ⟨N,ht⟩
    · right
      by_cases ht : ∃ i ≥ N, p i ≤ 0
      · obtain ⟨i,hi,h⟩ := ht
        right; refine ⟨i+1,fun j hj => ?_⟩
        induction hj with
        | refl => exact lt_of_lt_of_le (sub_neg.mp (hN i hi)) h
        | @step j hj' h => exact (sub_neg.mp (hN j (le_trans (Nat.le.step hi) hj'))).trans h
      · left; push_neg at ht; exact ⟨N,ht⟩

def InLines (L : Finset Dir) (v : V) := ∃ l ∈ L, cut l v = 0

theorem line_path {L : Finset Dir} {p : ℕ → V} (hc : ∀ i, InLines L (p i))
    (hp : ∀ l, Poly (fun i => cut l (p i))) : ∃ l ∈ L, ∀ i, cut l (p i) = 0 := by
  classical
  by_contra! h
  have aux (s : Finset Dir) (hs : s ⊆ L) :
      ∃ N : ℕ, ∀ n ≥ N, ∀ l ∈ s, cut l (p n) ≠ 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert a s ha ih =>
      obtain ⟨N,hN⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) hs)
      have haL := hs (Finset.mem_insert_self a s)
      have aa : ∃ M, ∀ n ≥ M, cut a (p n) ≠ 0 := by
        rcases (hp a).sign with h0 | ⟨M,hM⟩ | ⟨M,hM⟩
        · obtain ⟨n,hn⟩ := h a haL; exact (hn (h0 n)).elim
        · exact ⟨M,fun n hn => (hM n hn).ne'⟩
        · exact ⟨M,fun n hn => (hM n hn).ne⟩
      obtain ⟨M,hM⟩ := aa
      refine ⟨max N M,fun n hn l hl => ?_⟩
      rcases Finset.mem_insert.mp hl with rfl | he
      · exact hM n (by omega)
      · exact hN n (by omega) _ he
  obtain ⟨N,hN⟩ := aux L (by exact Finset.Subset.refl _)
  obtain ⟨l,hl,he⟩ := hc N
  exact hN N le_rfl l hl he

def AddOn (A : Subgroup G) (f : G → V) :=
  ∀ x ∈ A, ∀ y ∈ A, f (x*y) = f x + f y

theorem AddOn.one {A : Subgroup G} {f : G → V} (h : AddOn A f) : f 1 = 0 := by
  have e := h 1 A.one_mem 1 A.one_mem
  rw [one_mul] at e
  exact (add_left_cancel (show f 1 + 0 = f 1 + f 1 by rw [add_zero]; exact e)).symm

theorem AddOn.inv {A : Subgroup G} {f : G → V} (h : AddOn A f) {a} (ha : a ∈ A) :
    f a⁻¹ = -f a := by
  have e := h a⁻¹ (A.inv_mem ha) a ha
  rw [inv_mul_cancel,h.one] at e
  exact eq_neg_of_add_eq_zero_left e.symm

end K2198
