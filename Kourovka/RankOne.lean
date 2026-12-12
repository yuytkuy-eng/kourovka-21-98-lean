import Kourovka.Plane
import Kourovka.TorsionFreePart

/-! Rule out two independent basis elements by projecting to the rational
plane. -/

namespace K2198
universe u
variable {G : Type u} [Group G]
open Subgroup
open scoped BigOperators


def SmallImage (G : Type u) [Group G] :=
  ∀ p : G → V, (∀ x y, p (x*y) = p x + p y) → ∃ z : Dir, ∀ x, cut z (p x) = 0

theorem SmallImage.surj {B : Type*} [Group B] (h : SmallImage G)
    {q : G →* B} (hq : Function.Surjective q) : SmallImage B := by
  intro p hp
  obtain ⟨z,hz⟩ := h (fun x => p (q x)) (by intros; dsimp only; rw [map_mul,hp])
  refine ⟨z,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := hq y
  exact hz x

theorem basis_cyclic {B : Type u} [CommGroup B] {n : ℕ}
    (b : Basis (Fin n) ℤ (Additive B)) (h : SmallImage B) : IsCyclic B := by
  have unique (i j : Fin n) : i = j := by
    by_contra ne
    let p : B → V := fun x =>
      ((b.equivFun (Additive.ofMul x) i : ℚ), (b.equivFun (Additive.ofMul x) j : ℚ))
    have lin (x y) : p (x*y) = p x + p y := by
      unfold p
      rw [show Additive.ofMul (x*y) = Additive.ofMul x + Additive.ofMul y from rfl,map_add]
      simp
    obtain ⟨l,hl⟩ := h p lin
    have h1 := hl (b i).toMul
    have h2 := hl (b j).toMul
    cases l with
    | none => simp [p,cut,Basis.equivFun_self] at h1
    | some r => simp [p,cut,Basis.equivFun_self,Ne.symm ne] at h2
  by_cases he : Nonempty (Fin n)
  · obtain ⟨i⟩ := he
    refine ⟨(b i).toMul,fun x => ⟨b.equivFun (Additive.ofMul x) i,?_⟩⟩
    apply Additive.ofMul.injective
    apply b.equivFun.injective
    change b.equivFun ((b.equivFun (Additive.ofMul x) i) • b i) = _
    rw [map_smul]
    funext j
    rw [unique j i]
    simp [Basis.equivFun_self]
  · refine ⟨1,fun x => ⟨0,?_⟩⟩
    apply Additive.ofMul.injective
    apply b.equivFun.injective
    funext i
    exact (he ⟨i⟩).elim

theorem abelian_case {A : Type u} [CommGroup A] [Group.FG A] (h : SmallImage A) :
    FiniteByCyclic A := by
  obtain ⟨_,⟨b⟩⟩ := quotient_basis A
  exact ⟨CommGroup.torsion A,inferInstance,finite_torsion A,
    basis_cyclic b (h.surj (QuotientGroup.mk'_surjective _))⟩
end K2198
