import Kourovka.Maps
import Kourovka.Paths
import Kourovka.Box

/-! In a putative counterexample, increasing one leaf to a sufficiently deep level forces the new
subgroup into the kernel. -/

namespace K2198
universe u
variable {G : Type u} [Group G]
open Subgroup
open scoped BigOperators

variable {w : Word} {k : Idx w → ℕ} {L : Finset Dir} {f : G → V}
theorem reduce_depth [IsSolvable G] (hf : AddOn (U G w k) f)
    (hc : ∀ g ∈ X G w k, InLines L (f g)) (bad : ¬ Single (U G w k) f L)
    (improved : ∀ i t, k i < t → Single (U G w (up k i t)) f L)
    (r : ℕ) (hr : ∀ i, k i ≤ r) :
    ∀ i t, r ≤ t → k i < t → ∀ g ∈ U G w (up k i t), f g = 0 := by
  classical
  obtain ⟨d,hd⟩ := IsSolvable.solvable (G := G)
  by_contra! e
  let P := fun t => ∃ i, r ≤ t ∧ k i < t ∧ ∃ g ∈ U G w (up k i t), f g ≠ 0
  have ub : ∀ m, P m → m ≤ d := by
    rintro m ⟨i,_,_,g,hg,hne⟩
    by_contra! hem
    have he : g ∈ D G m := by simpa using Ule G (up k i m) i hg
    have hz := Dmono hem.le he
    rw [D,hd,mem_bot] at hz
    exact hne (hz.symm ▸ hf.one)
  obtain ⟨i,t,ht,hk,g,hg,he⟩ := e
  have pe : P t := ⟨i,ht,hk,g,hg,he⟩
  let n := Nat.findGreatest P d
  obtain ⟨j,hrn,hjn,x,hx,hne⟩ := (show P n from Nat.findGreatest_spec (ub _ pe) pe)
  have kill (a : Idx w) (b : G) (hb : b ∈ U G w (up k a (n+1))) : f b = 0 := by
    apply Classical.byContradiction
    intro hh0
    have pn : P (n+1) := ⟨a,by omega,by have := hr a; omega,b,hb,hh0⟩
    exact (Nat.not_succ_le_self n) (Nat.le_findGreatest (ub _ pn) pn)
  obtain ⟨l,hl,hL⟩ := improved j n hjn
  let H := (hf.closed l).sub
  let J := hf.zeroClosed.sub
  have nh : ¬U G w k ≤ H := fun h => bad ⟨l,hl,fun _ hh => (show _ ∈ H from h hh).2⟩
  have nj : ¬U G w (up k j n) ≤ J := fun h => hne (show _ ∈ J from h hx).2
  obtain ⟨a,b,ha,hb,hab⟩ := simultaneous H J (Finset.univ.erase j) _ _
    (fun i hi => (up_ne (Finset.mem_erase.mp hi).1 k n).symm) nh nj
  have ho (i) (hi : i ≠ j) : b i = a i :=
    (hab i (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩)).symm
  have na : cut l (f (ev w a)) ≠ 0 := fun e => ha.2 ⟨gen ha.1,e⟩
  have nb : f (ev w b) ≠ 0 := fun e => hb.2 ⟨upmono hjn.le (gen hb.1),e⟩
  obtain ⟨m,_,hm⟩ := hc _ ⟨a,ha.1,rfl⟩
  have nz : f (ev w a) ≠ 0 := fun z => na (by rw [z,map_zero])
  have hBox : ∀ y ∈ Box w n a, y ∈ (hf.closed m).sub := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨q,_,haq,hyq⟩ := line_join hf hc n (fun i => (hr i).trans hrn) kill a y ha.1 hy
    have e : m = q := Classical.byContradiction fun h => nz (sep h hm haq)
    subst q
    refine ⟨gen ?_,hyq⟩
    intro i
    simpa using (D G (k i)).mul_mem (ha.1 i) (Dmono ((hr i).trans hrn) (hy i))
  let S := (hf.closed m).sub
  have bb : b j ∈ D G n := by simpa using hb.1 j
  have hnew := box_replace w n a b j bb ho (fun z => ∀ u ∈ D G n, cj z u ∈ S)
    (fun x y h1 h2 u hu => by rw [cj_mul]; exact S.mul_mem (h1 u hu) (h2 u hu))
    (fun x y h1 h2 u hu => by rw [cj_cj]; exact h1 _ (mul_mem h2 hu))
    (fun p hp q hq u hu => by
      rw [cj_mul,cj_inv]
      exact S.mul_mem (S.inv_mem (hBox _ (box_cj hp hu))) (hBox _ (box_cj hq hu)))
  have hh : ev w b ∈ S := by simpa [cj] using hnew 1 (one_mem _)
  exact nb (sep (show m ≠ l from fun e => na (e ▸ hm)) hh.2 (hL _ (gen hb.1)))
end K2198
