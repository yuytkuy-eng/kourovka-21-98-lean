import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A bracket tree has one fresh variable at each leaf. There are no
  variable labels which could inadvertently identify two leaves. -/
namespace K2198

inductive Word where
  | var
  | br (l r : Word)

def Idx : Word → Type
  | .var => Unit
  | .br l r => Idx l ⊕ Idx r

noncomputable instance idxFinite (w : Word) : Fintype (Idx w) := by
  induction w with
  | var => exact inferInstanceAs (Fintype Unit)
  | br l r ih il => exact inferInstanceAs (Fintype (Idx l ⊕ Idx r))

instance idxNE (w : Word) : Nonempty (Idx w) := by
  induction w with
  | var => exact ⟨()⟩
  | br l r ih _ => exact ⟨Sum.inl (α := Idx l) (β := Idx r) (Classical.choice ih)⟩

universe u
variable {G : Type u} [Group G]
def cj (a b : G) := b⁻¹ * a * b
def cp (a b : G) := a⁻¹ * b⁻¹ * a * b
@[simp] theorem cp_one (a : G) : cp a 1 = 1 := by simp [cp]
@[simp] theorem one_cp (a : G) : cp 1 a = 1 := by simp [cp]
theorem cp_rev (a b : G) : cp b a = (cp a b)⁻¹ := by simp [cp, mul_assoc]
theorem cj_cj (a b c : G) : cj (cj a b) c = cj a (b*c) := by simp [cj,mul_assoc]
theorem cp_cj (a b c : G) : cp (cj a c) (cj b c) = cj (cp a b) c := by
  unfold cp cj; group
theorem cpRight (a b d : G) : cp a (b*d) = cp a b * cp (cj a b) d := by
  unfold cp cj; group
theorem cpLeft (a b d : G) :
    cp (a*d) b = cp a b * cj (cp d (cj b a)) (cp a b) := by
  unfold cp cj; group
theorem cp_mul (a b d : G) :
    cp (a*d) b = cj (cp a b) d * cp d b := by unfold cp cj; group

def ev : (w : Word) → (Idx w → G) → G
  | .var, x => x ()
  | .br l r, x => cp (ev l (fun i => x (Sum.inl i))) (ev r (fun i => x (Sum.inr i)))

def values (G : Type u) [Group G] (w : Word) : Set G := Set.range (ev (G := G) w)
def verbal (G : Type u) [Group G] (w : Word) : Subgroup G := Subgroup.closure (values G w)

/-- Equivalent to containment in finitely many cyclic subgroups of the ambient group. -/
def Covered (X : Set G) : Prop :=
  ∃ S : Set G, S.Finite ∧ ∀ x ∈ X, ∃ z ∈ S, x ∈ Subgroup.zpowers z

def FiniteByCyclic (A : Type u) [Group A] : Prop :=
  ∃ N : Subgroup A, ∃ _ : N.Normal, Finite N ∧ IsCyclic (A ⧸ N)

def Problem (G : Type u) [Group G] (w : Word) : Prop :=
  Covered (values G w) → FiniteByCyclic (verbal G w)

theorem ev_cj (w : Word) (x : Idx w → G) (g : G) :
    ev w (fun i => cj (x i) g) = cj (ev w x) g := by
  induction w with
  | var => rfl
  | br l r hl hr => rw [ev, ev, ← cp_cj, ← hl, ← hr]

theorem ev_map {B : Type*} [Group B] (f : G →* B) (w : Word) (x : Idx w → G) :
    f (ev w x) = ev w (fun i => f (x i)) := by
  induction w with
  | var => rfl
  | br l r hl hr => simp only [ev, cp, map_mul, map_inv, hl, hr]

theorem ev_vanish (w : Word) (x : Idx w → G) (i : Idx w) (h : x i = 1) :
    ev w x = 1 := by
  induction w with
  | var => cases i; exact h
  | br l r hl hr =>
    rw [ev]
    cases i with
    | inl i => rw [hl _ i h,one_cp]
    | inr i => rw [hr _ i h,cp_one]

abbrev D (G : Type*) [Group G] (k : ℕ) := derivedSeries G k
theorem Dmono {i j : ℕ} (h : i ≤ j) : D G j ≤ D G i := by
  induction h with
  | refl => exact le_rfl
  | @step j _ ih =>
    letI := derivedSeries_normal G j
    exact (Subgroup.commutator_le_left (D G j) (D G j)).trans ih

theorem cjD {k : ℕ} {x : G} (hx : x ∈ D G k) (g : G) : cj x g ∈ D G k :=
  (derivedSeries_normal G k).conj_mem' x hx g

theorem cpD {k : ℕ} {x y : G} (hx : x ∈ D G k) (hy : y ∈ D G k) : cp x y ∈ D G (k+1) := by
  have e : cp x y = ⁅x⁻¹,y⁻¹⁆ := by simp [cp, commutatorElement_def]
  rw [e]
  exact Subgroup.commutator_mem_commutator ((D G k).inv_mem hx) ((D G k).inv_mem hy)

def Fits {w : Word} (k : Idx w → ℕ) (x : Idx w → G) := ∀ i, x i ∈ D G (k i)
def X (G : Type u) [Group G] (w : Word) (k : Idx w → ℕ) : Set G :=
  {g | ∃ x : Idx w → G, Fits k x ∧ ev w x = g}
def U (G : Type u) [Group G] (w : Word) (k : Idx w → ℕ) := Subgroup.closure (X G w k)

end K2198
