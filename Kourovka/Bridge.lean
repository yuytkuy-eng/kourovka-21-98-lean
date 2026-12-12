import Kourovka.SolvableLines
import Kourovka.RankOne
import Kourovka.FiniteDerived

/-! Use the line theorem to treat the case where the verbal subgroup is
abelian. -/

namespace K2198
universe u
variable {G : Type u} [Group G]
open Subgroup
open scoped BigOperators

variable {w : Word}

theorem full_X (G : Type u) [Group G] (w : Word) :
    X G w (fun _ => 0) = values G w := by
  ext y
  constructor
  · rintro ⟨x,_,h⟩; exact ⟨x,h⟩
  · rintro ⟨x,rfl⟩; exact ⟨x,fun _ => mem_top _,rfl⟩

theorem full_U (G : Type u) [Group G] (w : Word) :
    U G w (fun _ => 0) = verbal G w := by rw [U,full_X]; rfl

instance verbal_normal (G : Type u) [Group G] (w : Word) : (verbal G w).Normal := by
  rw [← full_U]; infer_instance

theorem dir_exists (v : V) : ∃ z, cut z v = 0 := by
  by_cases he : v.1 = 0
  · exact ⟨none,he⟩
  · exact ⟨some (v.2 / v.1),by simp [cut,div_mul_cancel₀ _ he]⟩

theorem cover_lines {Y : Set G} {f : G → V} (cov : Covered Y)
    (hf : AddOn (closure Y) f) : ∃ L : Finset Dir, ∀ g ∈ Y, InLines L (f g) := by
  classical
  obtain ⟨T,ft,le,cv,_⟩ := generators cov
  choose dir hd using dir_exists
  let S := (fun t => dir (f t)) '' T
  have fs : S.Finite := ft.image _
  refine ⟨fs.toFinset,?_⟩
  intro g hg
  obtain ⟨t,ht,hgt⟩ := cv g hg
  refine ⟨dir (f t),fs.mem_toFinset.mpr ⟨t,ht,rfl⟩,?_⟩
  have inc : zpowers t ≤ (hf.closed (dir (f t))).sub := zpowers_le_of_mem ⟨le ht,hd _⟩
  exact (show g ∈ (hf.closed (dir (f t))).sub from inc hgt).2

theorem solvable_small [IsSolvable G] (cov : Covered (values G w)) :
    SmallImage (verbal G w) := by
  classical
  intro p hp
  let W := verbal G w
  let f (x : G) := if h : x ∈ W then p ⟨x,h⟩ else 0
  have eq (x) (hx : x ∈ W) : f x = p ⟨x,hx⟩ := dif_pos hx
  have hf : AddOn W f := by
    intro x hx y hy
    rw [eq _ (mul_mem hx hy),eq _ hx,eq _ hy]
    exact hp ⟨x,hx⟩ ⟨y,hy⟩
  obtain ⟨L,hL⟩ := cover_lines cov hf
  have h := solveH (G := G) w (fun _ => 0) f L
  rw [full_U,full_X] at h
  obtain ⟨z,_,hz⟩ := h hf hL
  exact ⟨z,fun x => by rw [← eq x.val x.property]; exact hz _ x.property⟩

theorem commutative_case [IsSolvable G] (cov : Covered (values G w))
    (hab : ⁅verbal G w,verbal G w⁆ = ⊥) : FiniteByCyclic (verbal G w) := by
  have c (a b : verbal G w) : a * b = b * a := by
    apply Subtype.ext
    exact mem_centralizer_iff.mp (commutator_eq_bot_iff_le_centralizer.mp hab b.property)
      a a.property
  letI : CommGroup (verbal G w) := { (inferInstance : Group (verbal G w)) with mul_comm := c }
  letI : Group.FG (verbal G w) := closure_fg cov
  exact abelian_case (solvable_small cov)

end K2198
