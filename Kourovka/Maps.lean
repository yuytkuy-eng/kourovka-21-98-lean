import Kourovka.Plane

/-! State the line assertions for homomorphisms and crossed homomorphisms. Extend closed
predicates from values to the subgroup they generate. -/

namespace K2198
universe u
variable {G : Type u} [Group G]
open Subgroup
open scoped BigOperators

variable {w : Word} {k : Idx w → ℕ} {A : Subgroup G} {L : Finset Dir}
def Single (A : Subgroup G) (f : G → V) (L : Finset Dir) :=
  ∃ l ∈ L, ∀ g ∈ A, cut l (f g) = 0

def HomClaim (G : Type u) [Group G] (w : Word) :=
  ∀ (k : Idx w → ℕ) (f : G → V) (L : Finset Dir), AddOn (U G w k) f →
    (∀ g ∈ X G w k, InLines L (f g)) → Single (U G w k) f L

def Cross (A : Subgroup G) (c : G → G → V) :=
  ∀ g ∈ A, ∀ h ∈ A, ∀ a, c (g*h) a = c g a + c h (cj a g)
def Lies (l : Dir) (p : G → V) := ∀ a, cut l (p a) = 0
def CrossClaim (G : Type u) [Group G] (w : Word) :=
  ∀ (k : Idx w → ℕ) (c : G → G → V) (L : Finset Dir), Cross (U G w k) c →
    (∀ g ∈ X G w k, ∃ l ∈ L, Lies l (c g)) →
    ∃ l ∈ L, ∀ g ∈ U G w k, Lies l (c g)

structure Closed (A : Subgroup G) (P : G → Prop) : Prop where
  one : P 1
  mul : ∀ x ∈ A, ∀ y ∈ A, P x → P y → P (x*y)
  inv : ∀ x ∈ A, P x → P x⁻¹

def Closed.sub {P : G → Prop} (h : Closed A P) : Subgroup G where
  carrier := {g | g ∈ A ∧ P g}
  one_mem' := ⟨A.one_mem,h.one⟩
  mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1,h.mul _ ha.1 _ hb.1 ha.2 hb.2⟩
  inv_mem' := fun ha => ⟨inv_mem ha.1,h.inv _ ha.1 ha.2⟩

theorem Closed.all {P : G → Prop} (h : Closed (U G w k) P)
    (hx : ∀ x ∈ X G w k, P x) : ∀ g ∈ U G w k, P g := by
  have e : U G w k ≤ h.sub := (closure_le _).mpr fun x hg => ⟨subset_closure hg,hx x hg⟩
  exact fun _ hg => (show _ ∈ h.sub from e hg).2

theorem Closed.force [IsSolvable G] {P Q : G → Prop}
    (h : Closed (U G w k) P) (j : Closed (U G w k) Q)
    (hx : ∀ x ∈ X G w k, P x ∨ Q x) (hn : ¬ ∀ x ∈ U G w k, P x) :
    ∀ x ∈ U G w k, Q x := by
  have he : U G w k ≤ h.sub ∨ U G w k ≤ j.sub := two (fun x hg =>
    (hx x hg).imp (fun a => ⟨subset_closure hg,a⟩) (fun a => ⟨subset_closure hg,a⟩))
  rcases he with e|e
  · exact (hn fun _ hg => (show _ ∈ h.sub from e hg).2).elim
  · exact fun _ hg => (show _ ∈ j.sub from e hg).2

theorem AddOn.closed {f : G → V} (h : AddOn A f) (l : Dir) :
    Closed A (fun x => cut l (f x) = 0) where
  one := by simp [h.one]
  mul := by intro x hx y hy a b; rw [h _ hx _ hy,map_add,a,b,zero_add]
  inv := by intro x hx a; rw [h.inv hx,map_neg,a,neg_zero]

theorem AddOn.zeroClosed {f : G → V} (h : AddOn A f) : Closed A (fun x => f x = 0) where
  one := h.one
  mul := by intro x hx y hy a b; rw [h _ hx _ hy,a,b,zero_add]
  inv := by intro x hx a; rw [h.inv hx,a,neg_zero]

theorem single_of_all {f : G → V} (h : AddOn A f)
    (hc : ∀ g ∈ A, InLines L (f g)) : Single A f L := by
  by_cases hn : ∀ g ∈ A, f g = 0
  · obtain ⟨l,hl,_⟩ := hc _ A.one_mem
    exact ⟨l,hl,fun x hx => by rw [hn x hx,map_zero]⟩
  push_neg at hn
  obtain ⟨x,hx,e⟩ := hn
  obtain ⟨l,hl,hz⟩ := hc x hx
  refine ⟨l,hl,fun y hy => ?_⟩
  have pp (j : Dir) : Poly (fun i : ℕ => cut j (f (x*y^i))) := by
    apply Poly.step
    have he (i : ℕ) : cut j (f (x*y^(i+1))) - cut j (f (x*y^i)) = cut j (f y) := by
      rw [pow_succ,← mul_assoc,h _ (mul_mem hx (pow_mem hy i)) _ hy,map_add,add_sub_cancel_left]
    simp only [he]; exact .const _
  obtain ⟨j,_,hj⟩ := line_path (p := fun i => f (x*y^i))
    (fun i => hc _ (mul_mem hx (pow_mem hy i))) pp
  have hj0 : cut j (f x) = 0 := by simpa using hj 0
  have he : l = j := Classical.byContradiction fun ne => e (sep ne hz hj0)
  subst j
  simpa [h x hx y hy,hz] using hj 1

variable {c : G → G → V}
theorem Cross.one (h : Cross A c) (a : G) : c 1 a = 0 := by
  have e := h 1 A.one_mem 1 A.one_mem a
  simpa [cj] using e.symm
theorem Cross.inv (h : Cross A c) {g : G} (hg : g ∈ A) (a : G) :
    c g⁻¹ a = - c g (cj a g⁻¹) := by
  have e := h _ (inv_mem hg) _ hg a
  rw [inv_mul_cancel,h.one] at e
  exact eq_neg_of_add_eq_zero_left e.symm

theorem Cross.closed (h : Cross A c) (l : Dir) : Closed A (fun g => Lies l (c g)) where
  one := by intro a; rw [h.one,map_zero]
  mul := by intro x hx y hy u v a; rw [h _ hx _ hy,map_add,u a,v _,zero_add]
  inv := by intro x hx u a; rw [h.inv hx,map_neg,u _,neg_zero]

omit [Group G] in
theorem uniq_dir {p : G → V} {l j : Dir} (h : Lies l p) (e : l ≠ j)
    (h' : Lies j p) : ∀ a, p a = 0 := fun a => sep e (h a) (h' a)

theorem stable (A : Subgroup G) (p : G → V) : Closed A (fun g => ∀ a, p (cj a g) = p a) where
  one := by simp [cj]
  mul := by intro x _ y _ a b t; rw [← cj_cj,b,a]
  inv := by intro x _ a t; simpa [cj,mul_assoc] using (a (cj t x⁻¹)).symm

end K2198
