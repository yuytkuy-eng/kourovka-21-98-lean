import Kourovka.Fixed
import Mathlib.Tactic.Abel

/-! Deduce the crossed homomorphism assertion from the homomorphism assertion for the same
word. -/

namespace K2198
universe u
variable {G : Type u} [Group G]
open Subgroup
open scoped BigOperators

variable {w : Word} {k : Idx w → ℕ} {L : Finset Dir}
variable {c : G → G → V} [IsSolvable G]

def rx (c : G → G → V) (x y a : G) := c y (cj a x) - c y a

theorem cross_displacement (h : Cross (U G w k) c)
    (hc : ∀ g ∈ X G w k, ∃ l ∈ L, Lies l (c g))
    (bad : ∀ j ∈ L, ¬ ∀ g ∈ U G w k, Lies j (c g))
    (fx : ∀ x ∈ X G w k, ∀ y ∈ U G w k, Fixed (U G w k) c (cp x y))
    (x : G) (hx : x ∈ X G w k) (a : G) :
    AddOn (U G w k) (fun y => rx c x y a) := by
  have ux : x ∈ U G w k := subset_closure hx
  have he (y : G) : x*y = y*x*cp x y := by unfold cp; group
  have hh : Cross (U G w k) (rx c x) := by
    intro y hy z hz b
    have eq : c z (cj (cj b x) y) = c z (cj (cj b y) x) := by
      rw [cj_cj,cj_cj,he y,← cj_cj]
      exact (fx x hx y hy).1 z hz _
    unfold rx
    rw [h _ hy _ hz,h _ hy _ hz,eq]
    abel
  have rel (y) (hy : y ∈ U G w k) (b) :
      rx c x y b = rx c y x b + c (cp x y) b := by
    have hd : cp x y ∈ U G w k :=
      mul_mem (mul_mem (mul_mem (inv_mem ux) (inv_mem hy)) ux) hy
    have e := h x ux y hy b
    rw [he,h _ (mul_mem hy ux) _ hd,h _ hy _ ux,(fx x hx y hy).2 _ (mul_mem hy ux)] at e
    unfold rx
    apply (add_left_cancel (a := c x b))
    rw [← add_sub_assoc,← e]
    abel
  obtain ⟨j,hj,hxj⟩ := hc _ hx
  have inva : ∀ y ∈ U G w k, ∀ b ∈ U G w k, ∀ t,
      rx c x y (cj t b) = rx c x y t := by
    apply (h.closed j).force (fix_first hh _) _ (bad j hj)
    intro y hy
    by_cases e : Lies j (c y)
    · exact Or.inl e
    right
    intro b hb t
    obtain ⟨l,_,hl⟩ := hc _ hy
    have ne : l ≠ j := fun eq => e (eq ▸ hl)
    have uy : y ∈ U G w k := subset_closure hy
    apply sub_eq_zero.mp
    apply sep ne
    · unfold Lies at hl; unfold rx; simp only [map_sub,hl,sub_zero]
    · rw [rel y uy,rel y uy,(fx _ hx _ uy).2 b hb]
      unfold Lies at hxj; unfold rx; simp only [map_sub,map_add,hxj,sub_zero,zero_add,sub_self]
  intro y hy z hz
  exact (hh _ hy _ hz a).trans (by rw [inva z hz y hy a])

omit [IsSolvable G] in
theorem x_one : (1:G) ∈ X G w k := by
  exact ⟨fun _ => 1,fun _ => one_mem _,ev_vanish w _ (Classical.choice (idxNE w)) rfl⟩

theorem lift_cross (hc0 : HomClaim G w) : CrossClaim G w := by
  classical
  intro k c L h hc
  obtain ⟨d,hd⟩ := IsSolvable.solvable (G := G)
  induction hq : budget d k using Nat.strong_induction_on generalizing k with
  | h m ih =>
    by_contra bad0
    have bad (l) (hl : l ∈ L) : ¬∀ g ∈ U G w k, Lies l (c g) :=
      fun e => bad0 ⟨l,hl,e⟩
    have nz : U G w k ≠ ⊥ := by
      intro e
      obtain ⟨j,hj,h1⟩ := hc 1 x_one
      exact bad j hj (by rw [e]; simpa)
    have small (i : Idx w) : U G w (up k i (k i+1)) ≤ (fix_closed h).sub := by
      let k' := up k i (k i+1)
      have le : U G w k' ≤ U G w k := upmono (Nat.le_succ _)
      have cc : Cross (U G w k') c :=
        fun a ha b hb => h a (le ha) b (le hb)
      have cv : ∀ g ∈ X G w k', ∃ j ∈ L, Lies j (c g) := by
        rintro g ⟨x,hx,rfl⟩
        apply hc; refine ⟨x,fun a => Dmono ?_ (hx a),rfl⟩
        by_cases p : a = i
        · subst a; simp [k']
        · rw [show k' a = k a from up_ne p _ _]
      obtain ⟨l,hl,el⟩ := ih _ ((budget_lt (depth_bound hd nz i) (Nat.lt_succ_self _)).trans_eq hq)
        k' cc cv rfl
      exact fun g hg => ⟨le hg, fixed_of_line h hc (U G w k') le l el (bad _ hl) g hg⟩
    have ff : ∀ x ∈ X G w k, ∀ y ∈ U G w k, Fixed (U G w k) c (cp x y) := by
      rintro _ ⟨v,hv,rfl⟩ y hy
      have e := diff_all hv (y := fun i => cj (v i) y) (fun i => cjD (hv i) y)
        (fun i => k i+1) (fun i _ => by
          simpa [cp,cj,mul_assoc] using cpD (hv i) (Ule G k i hy))
        (fix_closed h).sub (fun i _ => small i)
      rw [ev_cj] at e
      rw [show cp (ev w v) y = (ev w v)⁻¹ * cj (ev w v) y by simp [cp,cj,mul_assoc]]
      exact e.2
    have vanish (f : G → V) (hf : AddOn (U G w k) f)
        (restr : ∀ x ∈ X G w k, ∀ j, Lies j (c x) → cut j (f x) = 0) :
        ∀ x ∈ U G w k, f x = 0 := by
      obtain ⟨j,hj,ej⟩ := hc0 k f L hf (fun x hx => by
        obtain ⟨l,hl,he⟩ := hc x hx
        exact ⟨l,hl,restr x hx l he⟩)
      apply (h.closed j).force hf.zeroClosed _ (bad j hj)
      intro x hx
      obtain ⟨l,hl,he⟩ := hc x hx
      by_cases e : j = l
      · exact Or.inl (e.symm ▸ he)
      · exact Or.inr (sep e (ej _ (subset_closure hx)) (restr _ hx _ he))
    have constant (y) (hy : y ∈ U G w k) : ∀ g ∈ U G w k, ∀ a, c y (cj a g) = c y a := by
      apply (stable _ _).all
      intro x hx a; apply sub_eq_zero.mp
      exact vanish _ (cross_displacement h hc bad ff x hx a)
        (fun z _ j hj => by unfold Lies at hj; simp only [rx,map_sub,hj,sub_self]) y hy
    obtain ⟨j,hj,_⟩ := hc 1 x_one
    apply bad j hj
    intro y hy a
    have ha : AddOn (U G w k) (fun z => c z a) :=
      fun z hz t ht => (h _ hz _ ht a).trans (by rw [constant t ht z hz])
    rw [show c y a = 0 from vanish _ ha (fun z _ _ h' => h' _) y hy,map_zero]
end K2198
