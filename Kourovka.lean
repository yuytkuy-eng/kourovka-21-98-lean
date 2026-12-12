import Kourovka.Bridge
import Kourovka.Pullback

/-! Reduce the question to an abelian verbal subgroup in a solvable quotient. The theorem `morigi`
accepts the covering subgroups directly. -/

namespace K2198
universe u
variable {G : Type u} [Group G]
open Subgroup
open scoped BigOperators


theorem contains_derived (G : Type u) [Group G] (w : Word) :
    ∃ d, D G d ≤ verbal G w := by
  induction w with
  | var =>
    refine ⟨0,?_⟩
    intro g _
    exact subset_closure ⟨fun _ => g,rfl⟩
  | br l r hl hr =>
    obtain ⟨m,hm⟩ := hl
    obtain ⟨n,hn⟩ := hr
    refine ⟨max m n + 1,?_⟩
    change ⁅D G (max m n),D G (max m n)⁆ ≤ _
    apply commutator_le.mpr
    intro x hx y hy
    rw [← full_U,show ⁅x,y⁆ = cp x⁻¹ y⁻¹ by simp [cp,commutatorElement_def]]
    apply pairU
    · rw [show kl (l := l) (r := r) (fun _ => 0) = (fun _ => 0) from rfl,full_U]
      exact inv_mem (hm (Dmono (le_max_left m n) hx))
    · rw [show kr (l := l) (r := r) (fun _ => 0) = (fun _ => 0) from rfl,full_U]
      exact inv_mem (hn (Dmono (le_max_right m n) hy))

theorem finite_bracket (W : Subgroup G) (h : Finite (commutator W)) :
    Finite (⁅W,W⁆ : Subgroup G) := by
  have e : (commutator W).map W.subtype = ⁅W,W⁆ := by
    change map W.subtype ⁅(⊤ : Subgroup W),⊤⁆ = _
    rw [map_commutator,← MonoidHom.range_eq_map,range_subtype]
  rw [← e]
  exact Finite.of_surjective _ (W.subtype.subgroupMap_surjective (commutator W))

variable {B : Type*} [Group B] {q : G →* B} {w : Word}

theorem map_values (sur : Function.Surjective q) (w : Word) :
    q '' values G w = values B w := by
  ext g
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_,(ev_map q w x).symm⟩
  · rintro ⟨y,rfl⟩
    choose x hx using fun i => sur (y i)
    exact ⟨ev w x,⟨x,rfl⟩,by simp [ev_map,hx]⟩

theorem map_verbal (sur : Function.Surjective q) (w : Word) :
    (verbal G w).map q = verbal B w := by
  rw [verbal,MonoidHom.map_closure,map_values sur]; rfl

theorem map_covered (sur : Function.Surjective q) (cov : Covered (values G w)) :
    Covered (values B w) := by
  obtain ⟨S,fs,hs⟩ := cov
  rw [← map_values sur]
  refine ⟨_,fs.image q,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨z,hz,h⟩ := hs x hx
  obtain ⟨a,rfl⟩ := mem_zpowers_iff.mp h
  exact ⟨q z,⟨z,hz,rfl⟩,mem_zpowers_iff.mpr ⟨a,(map_zpow q z a).symm⟩⟩

theorem solvable_of_ab_verbal (hab : ⁅verbal G w,verbal G w⁆ = ⊥) : IsSolvable G := by
  obtain ⟨n,hn⟩ := contains_derived G w
  refine ⟨n+1,eq_bot_iff.mpr ?_⟩
  change ⁅D G n,D G n⁆ ≤ ⊥
  rw [← hab]
  exact commutator_le.mpr fun _ hx _ hy => commutator_mem_commutator (hn hx) (hn hy)

/-- Kourovka Notebook 21.98. No finiteness, solvability or residual
finiteness hypothesis on the ambient group. -/
theorem kourovka_21_98 (G : Type u) [Group G] (w : Word) : Problem G w := by
  intro cov
  let W := verbal G w
  let K := ⁅W,W⁆
  let q := QuotientGroup.mk' K
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective K
  have ker : q.ker = K := QuotientGroup.ker_mk' K
  have fk : Finite q.ker := by
    rw [ker]
    exact finite_bracket W (finite_derived cov)
  have hab : ⁅verbal (G ⧸ K) w,verbal (G ⧸ K) w⁆ = ⊥ := by
    rw [← map_verbal sur,← map_commutator,Subgroup.map_eq_bot_iff,ker]
  letI : IsSolvable (G ⧸ K) := solvable_of_ab_verbal hab
  apply pull_subgroup q W fk
  rw [show W.map q = verbal (G ⧸ K) w from map_verbal sur w]
  exact commutative_case (map_covered sur cov) hab


/-- Statement with the covering family specified as subgroups. Each leaf
uses its own variable, even when the left and right trees are identical. -/
theorem morigi (G : Type u) [Group G] (w : Word) (C : Set (Subgroup G))
    (fin : C.Finite) (cyc : ∀ H ∈ C, IsCyclic H)
    (cover : ∀ x : Idx w → G, ∃ H ∈ C, ev w x ∈ H) :
    ∃ N : Subgroup (verbal G w), ∃ _ : N.Normal, Finite N ∧ IsCyclic (verbal G w ⧸ N) := by
  classical
  apply kourovka_21_98 G w
  letI : Finite C := fin
  have genH (H : C) : ∃ z, zpowers z = H.val :=
    (Subgroup.isCyclic_iff_exists_zpowers_eq_top _).mp (cyc _ H.property)
  choose z hz using genH
  refine ⟨Set.range z,Set.finite_range z,?_⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨H,hH,hx⟩ := cover x
  exact ⟨z ⟨H,hH⟩,⟨_,rfl⟩,by rw [hz]; exact hx⟩

end K2198

#print axioms K2198.kourovka_21_98
#print axioms K2198.morigi
