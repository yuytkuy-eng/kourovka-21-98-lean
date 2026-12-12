import Kourovka.Tree

/-! Lift finite-by-cyclicity through a surjection with finite
kernel. -/

namespace K2198
universe u
variable {G : Type u} [Group G]
open Subgroup
open scoped BigOperators


/-- Pull finite-by-cyclicity back along a surjection with finite kernel. -/
theorem pullback_fbc {B : Type*} [Group B] {q : G →* B}
    (sur : Function.Surjective q) (fk : Finite q.ker) (hb : FiniteByCyclic B) :
    FiniteByCyclic G := by
  classical
  obtain ⟨N,nN,fn,cy⟩ := hb
  let p := (QuotientGroup.mk' N).comp q
  have sp : Function.Surjective p := (QuotientGroup.mk'_surjective N).comp sur
  have mem (x : p.ker) : q x ∈ N := by
    have hmem : q x ∈ (QuotientGroup.mk' N).ker := x.property
    exact (le_of_eq (QuotientGroup.ker_mk' N)) hmem
  choose r hr using sur
  let t (x : p.ker) : q.ker := ⟨(x : G) * (r (q x))⁻¹,by
    rw [MonoidHom.mem_ker,map_mul,map_inv,hr,mul_inv_cancel]⟩
  have fin : Finite p.ker := by
    apply Finite.of_injective (fun x : p.ker => (t x, (⟨q x,mem x⟩ : N)))
    intro x y he
    have e1 : (x : G) * (r (q x))⁻¹ = (y : G) * (r (q y))⁻¹ :=
      congrArg (fun u => (u.1 : G)) he
    have e2 : q x = q y := congrArg (fun u => (u.2 : B)) he
    rw [e2] at e1
    exact Subtype.ext (mul_right_cancel e1)
  let e := (QuotientGroup.quotientKerEquivOfSurjective p sp).symm
  exact ⟨p.ker,inferInstance,fin,isCyclic_of_surjective e e.surjective⟩

theorem pull_subgroup {B : Type*} [Group B] (q : G →* B) (W : Subgroup G)
    (fk : Finite q.ker) (h : FiniteByCyclic (W.map q)) : FiniteByCyclic W := by
  apply pullback_fbc (q.subgroupMap_surjective W) _ h
  let f : (q.subgroupMap W).ker → q.ker := fun x => ⟨x.val.val,by
    have he := MonoidHom.mem_ker.mp x.property
    exact MonoidHom.mem_ker.mpr (congrArg Subtype.val he)⟩
  exact Finite.of_injective f (fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun z : q.ker => z.val) e)))

end K2198
