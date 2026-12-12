import Kourovka.Tree
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.EuclideanDomain.Int

/-! Separate the finite torsion subgroup and obtain an integral basis for the
quotient. -/

namespace K2198
universe u
variable {A : Type u} [CommGroup A]
open Subgroup

theorem finite_torsion_closure {S : Set A} (fs : S.Finite)
    (h : ∀ a ∈ S, IsOfFinOrder a) : (closure S : Set A).Finite := by
  induction S, fs using Set.Finite.induction_on with
  | empty => simp
  | @insert a S _ _ ih =>
    rw [Set.insert_eq,closure_union,← zpowers_eq_closure]
    have ha := (h a (Set.mem_insert _ _)).finite_zpowers
    apply (Set.Finite.image2 (· * ·) ha (ih (fun b hb => h b (Set.mem_insert_of_mem _ hb)))).subset
    exact fun _ hg => mem_sup.mp hg

theorem subgroup_fg [Group.FG A] (H : Subgroup A) : H.FG := by
  letI : Module.Finite ℤ (Additive A) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  let B := H.toAddSubgroup
  have hm : Module.Finite ℤ (AddSubgroup.toIntSubmodule B) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have ha : AddGroup.FG B := Module.Finite.iff_addGroup_fg.mp hm
  exact (fg_iff_add_fg _).mpr ((AddGroup.fg_iff_addSubgroup_fg _).mp ha)

theorem finite_torsion (A : Type u) [CommGroup A] [Group.FG A] :
    Finite (CommGroup.torsion A) := by
  obtain ⟨S,hS,fs⟩ := (fg_iff _).mp (subgroup_fg (CommGroup.torsion A))
  apply Set.finite_coe_iff.mpr
  rw [← hS]
  apply finite_torsion_closure fs
  intro x hx
  exact (CommGroup.mem_torsion _ _).mp (hS ▸ (show x ∈ closure S from subset_closure hx))

theorem quotient_basis (A : Type u) [CommGroup A] [Group.FG A] :
    ∃ n : ℕ, Nonempty (Basis (Fin n) ℤ (Additive (A ⧸ CommGroup.torsion A))) := by
  let B := A ⧸ CommGroup.torsion A
  letI : Module.Finite ℤ (Additive B) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  letI : NoZeroSMulDivisors ℤ (Additive B) := by
    constructor
    intro c x hx
    by_cases h : c = 0
    · exact Or.inl h
    right
    change x.toMul = 1
    by_contra he
    exact (Monoid.IsTorsionFree.quotient_torsion A) x.toMul he
      (isOfFinOrder_iff_zpow_eq_one.mpr ⟨c,h,hx⟩)
  obtain ⟨n,b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := Additive B)
  exact ⟨n,⟨b⟩⟩

end K2198
