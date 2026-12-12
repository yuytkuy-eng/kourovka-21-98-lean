import Kourovka.Node
import Kourovka.Cocycle
import Kourovka.Depth

/-! Induct on the remaining derived lengths and combine the additive and crossed homomorphism
arguments at a branch. -/

namespace K2198
universe u
variable {G : Type u} [Group G]
open Subgroup
open scoped BigOperators


variable {l r w : Word}

def AtMax (G : Type u) [Group G] (w : Word) :=
  ∀ (k : Idx w → ℕ) (f : G → V) (L : Finset Dir) (m : ℕ),
    (∀ i, k i ≤ m) → (∃ i, k i = m) → AddOn (U G w k) f →
    (∀ g ∈ X G w k, InLines L (f g)) → Quiet w k m f → Single (U G w k) f L

theorem from_max [IsSolvable G] (p : AtMax G w) : HomClaim G w := by
  classical
  intro k f L hf hc
  obtain ⟨d,hd⟩ := IsSolvable.solvable (G := G)
  induction hq : budget d k using Nat.strong_induction_on generalizing k with
  | h m ih =>
    by_contra bad
    have nz : U G w k ≠ ⊥ := by
      intro e
      apply bad
      apply single_of_all hf
      rw [e]
      simpa using hc _ x_one
    have improve (i : Idx w) (t : ℕ) (ht : k i < t) : Single (U G w (up k i t)) f L := by
      apply ih _ ((budget_lt (depth_bound hd nz i) ht).trans_eq hq) (up k i t) _ _ rfl
      · exact fun a ha b hb => hf a (upmono ht.le ha) b (upmono ht.le hb)
      · rintro g ⟨x,hx,rfl⟩
        apply hc; refine ⟨x,fun a => Dmono ?_ (hx a),rfl⟩
        by_cases he : a = i
        · subst a; simpa using ht.le
        · rw [up_ne he]
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ k Finset.univ_nonempty
    have hm (j) := hi j (Finset.mem_univ j)
    exact bad (p k f L (k i) hm ⟨i,rfl⟩ hf hc (reduce_depth hf hc bad improve (k i) hm))

/-- The child containing a deepest leaf gives an additive variable.
The other child gives a crossed homomorphism with conjugation on the index. -/
theorem combine (pl : AtMax G l) (cr : CrossClaim G r)
    (i : Idx l → ℕ) (j : Idx r → ℕ) (m : ℕ)
    (hm : ∀ a, i a ≤ m) (he : ∃ a, i a = m)
    {P : Subgroup G} [nP : P.Normal] {f : G → V} {L : Finset Dir} (hf : AddOn P f)
    (invf : ∀ b ∈ D G m, ∀ x ∈ P, f (cj x b) = f x)
    (pr : ∀ a ∈ U G l i, ∀ b ∈ U G r j, cp a b ∈ P)
    (cv : ∀ a ∈ X G l i, ∀ b ∈ X G r j, InLines L (f (cp a b)))
    (sm : ∀ u t, m ≤ t → i u < t → ∀ a ∈ U G l (up i u t),
      ∀ b ∈ U G r j, f (cp a b) = 0) :
    ∃ z ∈ L, ∀ a ∈ U G l i, ∀ b ∈ U G r j, cut z (f (cp a b)) = 0 := by
  classical
  have sub : U G l i ≤ D G m := by obtain ⟨u,rfl⟩ := he; exact Ule G i u
  have add (b) (hb : b ∈ U G r j) : AddOn (U G l i) (fun a => f (cp a b)) := by
    intro a ha d hd
    have hx : cj (cp a b) d ∈ P := nP.conj_mem' _ (pr _ ha _ hb) _
    dsimp only
    rw [cp_mul, hf _ hx _ (pr _ hd _ hb),invf d (sub hd) _ (pr _ ha _ hb)]
  let c := fun b a => if a ∈ U G l i then f (cp a b) else 0
  have cc : Cross (U G r j) c := by
    intro b hb d hd a
    have e : cj a b ∈ U G l i ↔ a ∈ U G l i := by
      constructor
      · intro h
        have h' : cj (cj a b) b⁻¹ ∈ U G l i := (Unorm G l i).conj_mem' _ h _
        rw [cj_cj,mul_inv_cancel] at h'
        simpa [cj] using h'
      · exact fun h => (Unorm G l i).conj_mem' _ h _
    by_cases ha : a ∈ U G l i
    · simp only [c, if_pos ha, if_pos (e.mpr ha)]
      rw [cpRight, hf _ (pr _ ha _ hb) _ (pr _ (e.mpr ha) _ hd)]
    · simp [c, ha, e]
  have lines : ∀ b ∈ X G r j, ∃ z ∈ L, Lies z (c b) := by
    intro b hb
    have hy : b ∈ U G r j := subset_closure hb
    obtain ⟨z,hz,ez⟩ := pl i (fun a => f (cp a b)) L m hm he (add b hy)
      (fun a ha => cv a ha b hb) (fun u t h1 h2 a ha => sm u t h1 h2 a ha b hy)
    refine ⟨z,hz,fun a => ?_⟩
    by_cases ha : a ∈ U G l i
    · simpa [c,ha] using ez a ha
    · simp [c,ha]
  obtain ⟨z,hz,ez⟩ := cr j c L cc lines
  exact ⟨z,hz,fun a ha b hb => by simpa [c,ha] using ez b hb a⟩
end K2198
