import Kourovka.Tree

/-! Collect the error term produced by changing a single leaf of a
word. -/

namespace K2198
universe u
variable {G : Type u} [Group G]

theorem cj_mul (a b c : G) : cj (a*b) c = cj a c * cj b c := by
  simp [cj, mul_assoc]
theorem cj_inv (a b : G) : cj (a⁻¹) b = (cj a b)⁻¹ := by simp [cj,mul_assoc]

theorem cp_keep (K : Subgroup G) {a b : G} (ha : a ∈ K)
    (hb : ∀ g ∈ K, cj g b ∈ K) : cp a b ∈ K := by
  rw [show cp a b = a⁻¹ * cj a b by simp [cp,cj,mul_assoc]]
  exact K.mul_mem (K.inv_mem ha) (hb a ha)

theorem stable_ev (K : Subgroup G) (w : Word) (x : Idx w → G)
    (hn : ∀ i, x i ∈ K.normalizer) : ev w x ∈ K.normalizer := by
  induction w with
  | var => exact hn ()
  | br l r ih ij =>
    rw [ev]
    exact K.normalizer.mul_mem (K.normalizer.mul_mem (K.normalizer.mul_mem
      (K.normalizer.inv_mem (ih _ fun i => hn (.inl i)))
      (K.normalizer.inv_mem (ij _ fun i => hn (.inr i))))
      (ih _ fun i => hn (.inl i))) (ij _ fun i => hn (.inr i))

theorem ev_inside (K : Subgroup G) (w : Word) (x : Idx w → G)
    (hn : ∀ i, x i ∈ K.normalizer) (i : Idx w) (h : x i ∈ K) :
    ev w x ∈ K := by
  induction w with
  | var => cases i; exact h
  | br l r ih ij =>
    rw [ev]
    cases i with
    | inl i =>
      refine cp_keep K (ih _ (fun j => hn (.inl j)) i h) ?_
      have e := K.normalizer.inv_mem (stable_ev K r (fun j => x (.inr j)) (fun j => hn (.inr j)))
      intro g hg
      have p := (e g).mp hg
      rw [inv_inv] at p
      exact p
    | inr i =>
      rw [cp_rev, K.inv_mem_iff]
      refine cp_keep K (ij _ (fun j => hn (.inr j)) i h) ?_
      have e := K.normalizer.inv_mem (stable_ev K l (fun j => x (.inl j)) (fun j => hn (.inl j)))
      intro g hg
      have p := (e g).mp hg
      rw [inv_inv] at p
      exact p

/-- Exact one-leaf expansion. All conjugations stay in K. Use with
    K = ⊤, a normal subgroup, or a subgroup of the group of sequences. -/
theorem change_one (K : Subgroup G) (w : Word) (x y z : Idx w → G) (i : Idx w)
    (hn : ∀ j, x j ∈ K.normalizer) (hi : x i ∈ K)
    (he : y i = x i * z i)
    (ho : ∀ j, j ≠ i → y j = x j ∧ z j = x j) :
    ∃ t : Idx w → G, (∀ j, t j ∈ K) ∧
      ev w y = ev w x * ev w (fun j => cj (z j) (t j)) := by
  induction w with
  | var =>
    cases i
    exact ⟨fun _ => 1, fun _ => K.one_mem, by simpa [ev,cj] using he⟩
  | br l r hl hr =>
    let a := ev l (fun j => x (.inl j))
    let b := ev r (fun j => x (.inr j))
    cases i with
    | inl i =>
      have ha : a ∈ K := ev_inside K l _ (fun j => hn (.inl j)) i hi
      have hc : cp a b ∈ K := ev_inside K (.br l r) x hn (.inl i) hi
      obtain ⟨t,ht,eq⟩ := hl (fun j => x (.inl j)) (fun j => y (.inl j))
        (fun j => z (.inl j)) i (fun j => hn (.inl j)) hi he
        (fun j hj => ho (.inl j) (fun e => hj (Sum.inl.inj e)))
      have f : (fun j : Idx r => y (.inr j)) = fun j => x (.inr j) :=
        funext fun j => (ho (.inr j) (by simp)).1
      have g : (fun j : Idx r => z (.inr j)) = fun j => x (.inr j) :=
        funext fun j => (ho (.inr j) (by simp)).2
      refine ⟨Sum.elim (fun j => t j * cp a b) (fun _ => a * cp a b), ?_, ?_⟩
      · rintro (j | j)
        · exact K.mul_mem (ht j) hc
        · exact K.mul_mem ha hc
      · have gg (j : Idx r) := congrFun g j
        simp only [ev, Sum.elim_inl, Sum.elim_inr, f, eq, cpLeft, gg, ← cp_cj,
          ← ev_cj, ← cj_cj, a, b]
    | inr i =>
      have hb : b ∈ K := ev_inside K r _ (fun j => hn (.inr j)) i hi
      obtain ⟨t,ht,eq⟩ := hr (fun j => x (.inr j)) (fun j => y (.inr j))
        (fun j => z (.inr j)) i (fun j => hn (.inr j)) hi he
        (fun j hj => ho (.inr j) (fun e => hj (Sum.inr.inj e)))
      have f : (fun j : Idx l => y (.inl j)) = fun j => x (.inl j) :=
        funext fun j => (ho (.inl j) (by simp)).1
      have g (j : Idx l) : z (.inl j) = x (.inl j) := (ho (.inl j) (by simp)).2
      refine ⟨Sum.elim (fun _ => b) t, ?_, ?_⟩
      · rintro (j | j)
        · exact hb
        · exact ht j
      · simp only [ev, Sum.elim_inl, Sum.elim_inr, f, eq, cpRight, g, ev_cj, b]

end K2198
