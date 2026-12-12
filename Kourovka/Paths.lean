import Kourovka.Plane
import Kourovka.Jets

/-! Apply the finite difference argument to word values along paths in
cosets. -/

namespace K2198
universe u
variable {G : Type u} [Group G]
open Subgroup
open scoped BigOperators

variable {w : Word} {k : Idx w → ℕ}

/-- Discrete polynomial lemma, for each rational linear coordinate. -/
theorem poly_eval {f : G → V} (hf : AddOn (U G w k) f) (l : Dir) (n : ℕ)
    (hn : ∀ i, k i ≤ n)
    (hz : ∀ (i : Idx w) (g : G), g ∈ U G w (up k i (n+1)) → f g = 0)
    (p : Idx w → Seq G) (hp : ∀ i, AllD (k i) (p i))
    (d : Idx w → ℕ) (hw : ∀ i, Weight n (d i) (p i)) :
    Poly (fun t => cut l (f (ev w p t))) := by
  classical
  let E : (Idx w → Seq G) → ℕ → ℚ := fun z t => cut l (f (ev w z t))
  induction m : ∑ i, d i using Nat.strong_induction_on generalizing p d with
  | h m ih =>
    let q := fun j => shift (p j)
    suffices Poly (fun t => E q t - E p t) by
      apply Poly.step
      have eq (t : ℕ) : E q t = E p (t+1) := by simp only [E,ev_seq,q,shift]
      simpa only [eq] using this
    refine steps p q (fun z => Poly (fun t => E z t - E p t)) ?_ ?_
    · simp only [sub_self]; exact .const 0
    intro z i hm hpz hi z' hi' he
    have fit (j) : AllD (k j) (z j) := by
      rcases hm j with h|h
      · rw [h]; exact hp j
      · rw [h]; exact fun t => hp j (t+1)
    have we (j) : Weight n (d j) (z j) := by
      rcases hm j with h|h
      · rw [h]; exact hw j
      · rw [h]; exact (hw j).shifted
    let e := Function.update z i (delta (p i))
    obtain ⟨s,hs,h⟩ := change_one (jets G n) w z z' e i
      (fun j => le_normalizer (we j).1) (we i).1
      (by rw [hi,hi']; simp [q,e,delta]) (fun j hj => ⟨he j hj,Function.update_of_ne hj _ _⟩)
    let a := fun j => cj (e j) (s j)
    have fa (j) : AllD (k j) (a j) := by
      apply AllD.conj
      by_cases hj : j = i
      · subst j; simp only [e,Function.update_self]
        exact fun t => Dmono (hn i) ((hw i).1.1 t)
      · rw [show e j = z j from Function.update_of_ne hj _ _]; exact fit j
    have eq (t) : E z' t - E p t = E z t - E p t + E a t := by
      have h1 : ev w z t ∈ U G w k := by rw [ev_seq]; exact gen (fun j => fit j t)
      have h2 : ev w a t ∈ U G w k := by rw [ev_seq]; exact gen (fun j => fa j t)
      have xx : ev w z' t = ev w z t * ev w a t := congrFun h t
      unfold E; rw [xx,hf _ h1 _ h2,map_add]; ring
    simp only [eq]
    apply Poly.add hpz
    by_cases e0 : d i = 0
    · have ez (t) : E a t = 0 := by
        unfold E; rw [ev_seq, hz i, map_zero]
        refine gen (fit_up (fun j => fa j t) i _ ?_)
        simp only [a,e,Function.update_self]
        exact cjD ((hw i).2.2 e0 t) (s i t)
      rw [show E a = fun _ => 0 from funext ez]; exact .const 0
    · let d' := Function.update d i (d i - 1)
      have sm : ∑ j, d' j < ∑ j, d j := by
        apply Finset.sum_lt_sum
        · intro j _; by_cases hj : j = i
          · subst j; simp [d']
          · simp [d',hj]
        · exact ⟨i,Finset.mem_univ _,by simp [d']; omega⟩
      refine ih _ (sm.trans_eq m) a fa d' ?_ rfl
      intro j; apply Weight.conj _ (hs j)
      by_cases hj : j = i
      · subst j; simp only [d',e,Function.update_self]; exact (hw i).drop
      · simp only [d',e,Function.update_of_ne hj]; exact we j

theorem line_join {f : G → V} {L : Finset Dir} (hf : AddOn (U G w k) f)
    (hc : ∀ g ∈ X G w k, InLines L (f g)) (n : ℕ) (hn : ∀ i, k i ≤ n)
    (hz : ∀ i g, g ∈ U G w (up k i (n+1)) → f g = 0)
    (x y : Idx w → G) (hx : Fits k x) (hy : ∀ i, (x i)⁻¹ * y i ∈ D G n) :
    ∃ l ∈ L, cut l (f (ev w x)) = 0 ∧ cut l (f (ev w y)) = 0 := by
  let p := fun i (t : ℕ) => x i * ((x i)⁻¹ * y i)^t
  have hp (i) : AllD (k i) (p i) :=
    fun t => mul_mem (hx i) (pow_mem (Dmono (hn i) (hy i)) t)
  have hw (i) : Weight n 2 (p i) := ⟨jet_path _ (hy i),by omega,by omega⟩
  have cv (t) : InLines L (f (ev w p t)) := by
    rw [ev_seq]; exact hc _ ⟨_,fun i => hp i t,rfl⟩
  obtain ⟨l,hl,h⟩ := line_path cv (fun l => poly_eval hf l n hn hz p hp (fun _ => 2) hw)
  refine ⟨l,hl,?_,?_⟩
  · simpa [ev_seq,p] using h 0
  · simpa [ev_seq,p] using h 1

end K2198
