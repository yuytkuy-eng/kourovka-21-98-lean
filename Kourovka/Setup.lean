import Kourovka.Variation

/-! Restrict each leaf to a derived subgroup. Control the change in the word value when several
inputs vary. -/

namespace K2198
universe u
variable {G : Type u} [Group G]
open Subgroup
open scoped BigOperators

variable {w : Word} {k : Idx w → ℕ}

theorem gen {x : Idx w → G} (h : Fits k x) : ev w x ∈ U G w k :=
  Subgroup.subset_closure ⟨x,h,rfl⟩

theorem ev_mem (N : Subgroup G) [hn : N.Normal] (x : Idx w → G) (i : Idx w)
    (hi : x i ∈ N) : ev w x ∈ N := by
  refine ev_inside N w x ?_ i hi
  intro j; rw [N.normalizer_eq_top]; exact mem_top _

theorem Ule (G : Type u) [Group G] (k : Idx w → ℕ) (i : Idx w) :
    U G w k ≤ D G (k i) := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨x,hx,rfl⟩
  letI := derivedSeries_normal G (k i)
  exact ev_mem _ x i (hx i)

theorem Xcj {x : G} (hx : x ∈ X G w k) (g : G) : cj x g ∈ X G w k := by
  obtain ⟨v,hv,rfl⟩ := hx
  exact ⟨_,fun j => cjD (hv j) g,ev_cj w v g⟩

instance Unorm (G : Type u) [Group G] (w : Word) (k : Idx w → ℕ) :
    (U G w k).Normal := by
  constructor
  intro x hx g
  suffices cj x g⁻¹ ∈ U G w k by simpa [cj] using this
  change x ∈ closure (X G w k) at hx
  induction hx using closure_induction with
  | mem a ha => exact subset_closure (Xcj ha _)
  | one => simp [cj]; exact (U G w k).one_mem
  | mul a b _ _ ih ij => rw [cj_mul]; exact mul_mem ih ij
  | inv a _ ih => rw [cj_inv]; exact inv_mem ih

theorem Um {k' : Idx w → ℕ} (h : ∀ i, k i ≤ k' i) : U G w k' ≤ U G w k := by
  apply Subgroup.closure_mono
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,fun i => Dmono (h i) (hx i),rfl⟩

open Classical in
noncomputable def up {w : Word} (k : Idx w → ℕ) (i : Idx w) (n : ℕ) := Function.update k i n

@[simp] theorem up_eq (k : Idx w → ℕ) (i : Idx w) (n : ℕ) : up k i n i = n := by
  simp [up]
theorem up_ne {i j : Idx w} (h : j ≠ i) (k : Idx w → ℕ) (n : ℕ) :
    up k i n j = k j := by simp [up,h]

theorem upmono {n : ℕ} {i : Idx w} (h : k i ≤ n) : U G w (up k i n) ≤ U G w k := by
  refine Um fun j => ?_
  by_cases e : j = i
  · subst j; simpa using h
  · rw [up_ne e]

theorem fit_up {x : Idx w → G} (hx : Fits k x) (i : Idx w) (n : ℕ) (h : x i ∈ D G n) :
    Fits (up k i n) x := by
  intro j; by_cases e : j = i
  · subst j; simpa using h
  · rw [up_ne e]; exact hx j

theorem diff_one {i : Idx w} {n : ℕ} {x y : Idx w → G}
    (h : Fits k x) (he : ∀ j, j ≠ i → y j = x j)
    (hk : (x i)⁻¹ * y i ∈ D G n) : (ev w x)⁻¹ * ev w y ∈ X G w (up k i n) := by
  classical
  let z := Function.update x i ((x i)⁻¹ * y i)
  have hz : Fits (up k i n) z := by
    intro j; by_cases a : j = i
    · subst j; simpa [z] using hk
    · simpa [z,a,up_ne a] using h j
  obtain ⟨t,_,e⟩ := change_one (⊤ : Subgroup G) w x y z i
    (fun _ => by rw [normalizer_eq_top]; trivial) (mem_top _)
    (by simp [z]) (fun j hj => ⟨he j hj,Function.update_of_ne hj _ _⟩)
  rw [e,inv_mul_cancel_left]
  exact ⟨_,fun j => cjD (hz j) (t j),rfl⟩

/-- Vary any number of coordinates, one at a time. -/
theorem steps {I : Type} [Fintype I] {A : Type*} (x y : I → A)
    (P : (I → A) → Prop) (base : P x)
    (step : ∀ (z : I → A) (i : I), (∀ j, z j = x j ∨ z j = y j) →
      P z → z i = x i → ∀ z' : I → A, z' i = y i → (∀ j, j ≠ i → z' j = z j) → P z') :
    P y := by
  classical
  suffices ∀ s : Finset I, P (fun j => if j ∈ s then y j else x j) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using base
  | @insert i s hi ih =>
    refine step _ i (fun j => by split <;> simp) ih (by simp [hi]) _ (by simp) ?_
    intro j hj; simp [hj]

theorem diff_all {x y : Idx w → G} (hx : Fits k x) (hy : Fits k y)
    (n : Idx w → ℕ) (hd : ∀ i, x i ≠ y i → (x i)⁻¹ * y i ∈ D G (n i))
    (H : Subgroup G) (hle : ∀ i, x i ≠ y i → U G w (up k i (n i)) ≤ H) :
    (ev w x)⁻¹ * ev w y ∈ H := by
  refine steps x y (fun z => (ev w x)⁻¹ * ev w z ∈ H) (by simp; exact H.one_mem) ?_
  intro z i hm hp hi z' hz he
  by_cases a : x i = y i
  · have ht : z' = z := funext fun j => by
      by_cases b : j = i
      · subst j; exact hz.trans (a.symm.trans hi.symm)
      · exact he j b
    rwa [ht]
  have h : Fits k z := fun j => (hm j).elim (fun e => e.symm ▸ hx j) (fun e => e.symm ▸ hy j)
  have hn : (z i)⁻¹ * z' i ∈ D G (n i) := by rw [hi,hz]; exact hd i a
  have hh := H.mul_mem hp (hle i a (subset_closure (diff_one h he hn)))
  simpa only [mul_assoc, mul_inv_cancel_left] using hh

end K2198
