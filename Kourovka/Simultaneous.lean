import Kourovka.Mix

/-! Synchronize inputs on selected leaves. In particular, a cover by two subgroups forces
containment in one of them. -/

namespace K2198
universe u
variable {G : Type u} [Group G]
open Subgroup
open scoped BigOperators

variable {w : Word} {k : Idx w → ℕ}
theorem exists_good {H : Subgroup G} (h : ¬ U G w k ≤ H) :
    ∃ x, Good H k x := by
  contrapose! h
  apply (closure_le _).mpr
  rintro _ ⟨x,hx,rfl⟩
  exact Classical.byContradiction fun e => h x ⟨hx,e⟩

theorem depth_bound {d : ℕ} (hd : D G d = ⊥) (hn : U G w k ≠ ⊥) (i : Idx w) :
    k i < d := by
  by_contra! h
  exact hn (le_bot_iff.mp ((Ule G k i).trans ((Dmono h).trans hd.le)))

noncomputable def budget {w : Word} (d : ℕ) (k : Idx w → ℕ) := ∑ j, (d - k j)

theorem budget_lt {d n : ℕ} {i : Idx w} (h : k i < d) (e : k i < n) :
    budget d (up k i n) < budget d k := by
  apply Finset.sum_lt_sum
  · intro j _
    by_cases hj : j = i
    · subst j; rw [up_eq]; omega
    · rw [up_ne hj]
  · exact ⟨i, Finset.mem_univ _, by rw [up_eq]; omega⟩

/-- Two independent successful tuples, with the variables in s identified. -/
theorem simultaneous [IsSolvable G] (H J : Subgroup G) (s : Finset (Idx w))
    (k l : Idx w → ℕ) (hs : ∀ j ∈ s, k j = l j)
    (h : ¬ U G w k ≤ H) (g : ¬ U G w l ≤ J) :
    ∃ a b, Good H k a ∧ Good J l b ∧ ∀ j ∈ s, a j = b j := by
  classical
  obtain ⟨d,hd⟩ := IsSolvable.solvable (G := G)
  induction s using Finset.strongInductionOn generalizing k l with
  | _ s ih =>
    by_contra fail
    induction n : budget d k using Nat.strong_induction_on generalizing k l with
    | h n recu =>
      by_cases se : s.Nonempty
      swap
      · obtain ⟨a,ha⟩ := exists_good h
        obtain ⟨b,hb⟩ := exists_good g
        exact fail ⟨a,b,ha,hb,fun j hj => (se ⟨j,hj⟩).elim⟩
      have low : ∀ j ∈ s, U G w (up k j (k j+1)) ≤ H ∨ U G w (up l j (l j+1)) ≤ J := by
        intro j hj
        by_cases a : U G w (up k j (k j+1)) ≤ H
        · exact Or.inl a
        right
        by_contra b
        have bd : k j < d := depth_bound hd (fun e => h (e.le.trans bot_le)) j
        have eq : ∀ p ∈ s, up k j (k j+1) p = up l j (l j+1) p := by
          intro p hp; by_cases e : p = j
          · subst p; rw [up_eq,up_eq,hs j hj]
          · rw [up_ne e, up_ne e, hs p hp]
        apply recu _ ((budget_lt bd (Nat.lt_succ_self _)).trans_eq n) _ _ eq a b
        · rintro ⟨x,y,hx,hy,he⟩
          apply fail
          have wk (m : Idx w → ℕ) (z : Idx w → G) (q : Fits (up m j (m j+1)) z) :
              Fits m z := by
            intro p; by_cases ep : p = j
            · subst p; exact Dmono (show m j ≤ up m j (m j+1) j by simp) (q j)
            · have q' := q p; rwa [up_ne ep] at q'
          exact ⟨x,y,⟨wk k x hx.1,hx.2⟩,⟨wk l y hy.1,hy.2⟩,he⟩
        · rfl
      obtain ⟨i,hi,hm⟩ := Finset.exists_max_image s k se
      obtain ⟨x,y,hx,hy,he⟩ := ih (s.erase i) (Finset.erase_ssubset hi) k l
        (fun j hj => hs j (Finset.mem_of_mem_erase hj)) h g
      have eq (j) (hj : j ∈ s) (ne : j ≠ i) := he j (Finset.mem_erase.mpr ⟨ne,hj⟩)
      obtain ⟨a,ha,ea,ma⟩ := change_good hx s i hi hm (y i) (by rw [hs i hi]; exact hy.1 i)
      obtain ⟨b,hb,eb,mb⟩ := change_good hy s i hi
        (fun j hj => by rw [← hs j hj, ← hs i hi]; exact hm j hj)
        (x i) (by rw [← hs i hi]; exact hx.1 i)
      rw [← hs i hi] at eb
      apply fail
      rcases ea with ea | ea
      · rcases eb with eb | eb
        · apply combine_near s k l H J hs low a b ha hb
          intro j hj; by_cases e : j = i
          · subst j
            exact ea.sym.trans ((near_swap (hx.1 i) (by rw [hs i hi]; exact hy.1 i)).trans eb)
          · have mj := mb j hj e
            rw [← hs j hj, ← eq j hj e] at mj
            exact (ma j hj e).sym.trans mj
        · apply combine_near s k l H J hs low x b hx hb
          intro j hj; by_cases e : j = i
          · subst j; exact eb
          · rw [hs j hj, eq j hj e]; exact mb j hj e
      · apply combine_near s k l H J hs low a y ha hy
        intro j hj; by_cases e : j = i
        · subst j; exact ea.sym
        · rw [← eq j hj e]; exact (ma j hj e).sym

theorem two [IsSolvable G] {H J : Subgroup G}
    (h : ∀ x ∈ X G w k, x ∈ H ∨ x ∈ J) : U G w k ≤ H ∨ U G w k ≤ J := by
  classical
  by_contra! he
  obtain ⟨x,y,hx,hy,eq⟩ := simultaneous H J Finset.univ k k (fun _ _ => rfl) he.1 he.2
  have f : x = y := funext fun j => eq j (Finset.mem_univ _)
  subst y
  exact (h _ ⟨x,hx.1,rfl⟩).elim hx.2 hy.2

end K2198
