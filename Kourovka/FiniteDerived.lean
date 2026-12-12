import Kourovka.Orbit
import Kourovka.Setup
import Mathlib.GroupTheory.Schreier

/-! Show that the verbal subgroup is finitely generated and has finite derived
subgroup. -/

namespace K2198
universe u
variable {G : Type u} [Group G]
open Subgroup
open scoped BigOperators


theorem generators {Y : Set G} (cov : Covered Y) :
    ∃ T : Set G, T.Finite ∧ T ⊆ closure Y ∧ (∀ y ∈ Y, ∃ t ∈ T, y ∈ zpowers t) ∧
      closure T = closure Y := by
  classical
  obtain ⟨S,fs,hs⟩ := cov
  have ex (z : G) : ∃ g, zpowers g = closure Y ⊓ zpowers z := by
    letI : IsCyclic (zpowers z) := (Subgroup.isCyclic_iff_exists_zpowers_eq_top _).mpr ⟨z,rfl⟩
    exact (Subgroup.isCyclic_iff_exists_zpowers_eq_top _).mp
      (Subgroup.isCyclic_of_le (inf_le_right : closure Y ⊓ zpowers z ≤ zpowers z))
  choose t ht using ex
  have le : t '' S ⊆ closure Y := by
    rintro _ ⟨z,_,rfl⟩
    exact zpowers_le.mp (by rw [ht]; exact inf_le_left)
  have cv (y) (hy : y ∈ Y) : ∃ g ∈ t '' S, y ∈ zpowers g := by
    obtain ⟨z,hz,h⟩ := hs y hy
    exact ⟨t z,⟨z,hz,rfl⟩,by rw [ht]; exact ⟨subset_closure hy,h⟩⟩
  refine ⟨_,fs.image t,le,cv,le_antisymm ((closure_le _).mpr le) ((closure_le _).mpr ?_)⟩
  intro y hy
  obtain ⟨g,hg,h⟩ := cv y hy
  exact zpowers_le_of_mem (subset_closure hg) h

theorem closure_fg {Y : Set G} (cov : Covered Y) : Group.FG (closure Y) := by
  obtain ⟨T,ft,_,_,ht⟩ := generators cov
  exact (Group.fg_iff_subgroup_fg _).mpr ((fg_iff _).mpr ⟨T,ht,ft⟩)

theorem verbal_fc {w : Word} (cov : Covered (values G w)) (x) (hx : x ∈ verbal G w) :
    (orbit x).Finite := by
  change x ∈ closure (values G w) at hx
  induction hx using closure_induction with
  | mem a ha =>
    apply orbit_finite
    obtain ⟨S,fs,hs⟩ := cov
    obtain ⟨v,rfl⟩ := ha
    refine ⟨S,fs,?_⟩
    rintro _ ⟨g,rfl⟩
    exact hs _ ⟨_,ev_cj w v g⟩
  | one =>
    apply (Set.finite_singleton 1).subset
    rintro _ ⟨g,rfl⟩; simp [cj]
  | mul a b _ _ ia ib =>
    apply (Set.Finite.image2 (· * ·) ia ib).subset
    rintro _ ⟨g,rfl⟩
    exact ⟨_,⟨g,rfl⟩,_,⟨g,rfl⟩,(cj_mul _ _ _).symm⟩
  | inv a _ ia =>
    apply (ia.image (·⁻¹)).subset
    rintro _ ⟨g,rfl⟩
    exact ⟨_,⟨g,rfl⟩,(cj_inv _ _).symm⟩

/-- Record conjugation on a finite generating set. Two such records
determine the commutator, so Schur's theorem applies. -/
theorem finite_comm_set {W : Subgroup G} {T : Set G} (ft : T.Finite)
    (hw : closure T = W) (fo : ∀ t ∈ T, (orbit t).Finite) : Finite (commutatorSet W) := by
  classical
  letI : Finite T := ft
  letI (t : T) : Finite (orbit (t : G)) := fo _ t.property
  let code (a : W) : ∀ t : T, orbit (t : G) := fun t => ⟨cj (t : G) (a : G)⁻¹,_,rfl⟩
  have equal {a b : W} (e : code a = code b) (g : W) :
      a * g * a⁻¹ = b * g * b⁻¹ := by
    have hg : (g : G) ∈ closure T := hw.symm ▸ g.property
    suffices aux : ∀ x ∈ closure T, cj x (a : G)⁻¹ = cj x (b : G)⁻¹ by
      apply Subtype.ext
      simpa [cj] using aux _ hg
    intro x hx
    induction hx using closure_induction with
    | mem x hx => exact congrArg Subtype.val (congrFun e ⟨x,hx⟩)
    | one => simp [cj]
    | mul x y _ _ ix iy => rw [cj_mul,cj_mul,ix,iy]
    | inv x _ ix => rw [cj_inv,cj_inv,ix]
  have ex (g : commutatorSet W) : ∃ a b : W, ⁅a,b⁆ = (g : W) := g.property
  choose a b he using ex
  apply Finite.of_injective (fun g => (code (a g), code (b g)))
  intro x y h
  have ea : code (a x) = code (a y) := congrArg Prod.fst h
  have eb : code (b x) = code (b y) := congrArg Prod.snd h
  apply Subtype.ext
  rw [← he,← he,commutatorElement_def,commutatorElement_def,equal ea]
  simpa [mul_assoc] using congrArg (fun t => a y * t) (equal eb (a y)⁻¹)

theorem finite_derived {w : Word} (cov : Covered (values G w)) :
    Finite (commutator (verbal G w)) := by
  obtain ⟨T,ft,le,_,ht⟩ := generators cov
  letI : Finite (commutatorSet (verbal G w)) :=
    finite_comm_set ft ht (fun t ht => verbal_fc cov t (le ht))
  infer_instance
end K2198
