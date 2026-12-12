import Kourovka.Join

/-! Prove the line assertion for all bracket trees in a solvable
group. -/

namespace K2198
universe u
variable {G : Type u} [Group G]
open Subgroup
open scoped BigOperators


theorem branch {l r : Word} (pl : AtMax G l) (pr : AtMax G r)
    (cl : CrossClaim G l) (cr : CrossClaim G r) : AtMax G (.br l r) := by
  intro k f L m hm he hf hc q
  have invf := fun b (hb : b ∈ D G m) => q.inv_by hf hm hb
  have pair : ∀ a ∈ U G l (kl k), ∀ b ∈ U G r (kr k), cp a b ∈ U G (.br l r) k :=
    fun _ ha _ hb => pairU ha hb
  have cv : ∀ a ∈ X G l (kl k), ∀ b ∈ X G r (kr k), InLines L (f (cp a b)) :=
    fun _ ha _ hb => hc _ (pairX ha hb)
  obtain ⟨i,hi⟩ := he
  cases i with
  | inl i =>
    have sm : ∀ u t, m ≤ t → kl k u < t → ∀ a ∈ U G l (up (kl k) u t),
        ∀ b ∈ U G r (kr k), f (cp a b) = 0 := by
      intro u t h1 h2 a ha b hb
      apply q (.inl u) t h1 h2
      apply pairU
      · rwa [(left_up k u t).1]
      · rwa [(left_up k u t).2]
    obtain ⟨z,hz,ez⟩ := combine pl cr (kl k) (kr k) m (fun u => hm (.inl u))
      ⟨i,hi⟩ hf invf pair cv sm
    refine ⟨z,hz,(hf.closed z).all ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact ez _ (gen (k := kl k) (fun u => hx (.inl u))) _
      (gen (k := kr k) (fun u => hx (.inr u)))
  | inr i =>
    have sm : ∀ u t, m ≤ t → kr k u < t → ∀ b ∈ U G r (up (kr k) u t),
        ∀ a ∈ U G l (kl k), f (cp b a) = 0 := by
      intro u t h1 h2 b hb a ha
      apply q (.inr u) t h1 h2
      rw [cp_rev,inv_mem_iff]
      apply pairU
      · rwa [(right_up k u t).1]
      · rwa [(right_up k u t).2]
    have p' : ∀ b ∈ U G r (kr k), ∀ a ∈ U G l (kl k), cp b a ∈ U G (.br l r) k := by
      intro b hb a ha
      rw [cp_rev]; exact inv_mem (pair a ha b hb)
    have c' : ∀ b ∈ X G r (kr k), ∀ a ∈ X G l (kl k), InLines L (f (cp b a)) := by
      intro b hb a ha
      obtain ⟨z,hz,ez⟩ := cv a ha b hb
      refine ⟨z,hz,?_⟩
      rw [cp_rev, hf.inv (pair _ (subset_closure ha) _ (subset_closure hb)),map_neg,ez,neg_zero]
    obtain ⟨z,hz,ez⟩ := combine pr cl (kr k) (kl k) m (fun u => hm (.inr u))
      ⟨i,hi⟩ hf invf p' c' sm
    refine ⟨z,hz,(hf.closed z).all ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    have ha := gen (x := fun u => x (.inl u)) (k := kl k) (fun u => hx (.inl u))
    have hb := gen (x := fun u => x (.inr u)) (k := kr k) (fun u => hx (.inr u))
    rw [ev,cp_rev,hf.inv (p' _ hb _ ha),map_neg,ez _ hb _ ha,neg_zero]

theorem solveH [IsSolvable G] (w : Word) : HomClaim G w := by
  apply from_max
  induction w with
  | var =>
    intro k f L m _ _ hf hc _
    apply single_of_all hf
    intro g hg
    exact hc g ⟨fun _ => g,by intro i; cases i; exact Ule G k () hg,rfl⟩
  | br l r hl hr =>
    exact branch hl hr (lift_cross (from_max hl)) (lift_cross (from_max hr))

end K2198
