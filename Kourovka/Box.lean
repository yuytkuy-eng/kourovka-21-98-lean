import Kourovka.Setup

/-! Extract values with one deep input from differences of word values on a product of
cosets. -/

namespace K2198
universe u
variable {G : Type u} [Group G]
open Subgroup
open scoped BigOperators

variable {w : Word} {n : ℕ}
def Box (w : Word) (n : ℕ) (x : Idx w → G) : Set G :=
  {g | ∃ y, (∀ i, (x i)⁻¹ * y i ∈ D G n) ∧ ev w y = g}

theorem box_self (x : Idx w → G) (n : ℕ) : ev w x ∈ Box w n x :=
  ⟨x,fun _ => by rw [inv_mul_cancel]; exact one_mem _,rfl⟩

theorem box_cj {x : Idx w → G} {a d : G} (ha : a ∈ Box w n x) (hd : d ∈ D G n) :
    cj a d ∈ Box w n x := by
  obtain ⟨y,hy,rfl⟩ := ha
  refine ⟨_,fun i => ?_,ev_cj w y d⟩
  have h : cp (y i) d ∈ D G n := by
    rw [cp_rev, inv_mem_iff]
    exact cp_keep _ hd (fun _ h => cjD h _)
  simpa [cp,cj,mul_assoc] using (D G n).mul_mem (hy i) h

theorem box_pair {l r : Word} {x : Idx (.br l r) → G} {a b : G}
    (ha : a ∈ Box l n (fun j => x (.inl j))) (hb : b ∈ Box r n (fun j => x (.inr j))) :
    cp a b ∈ Box (.br l r) n x := by
  obtain ⟨y,hy,rfl⟩ := ha
  obtain ⟨z,hz,rfl⟩ := hb
  exact ⟨Sum.elim y z,by rintro (i|i); exact hy i; exact hz i,rfl⟩

theorem box_diff {a : Idx w → G} {p q : G} (hp' : p ∈ Box w n a) (hq : q ∈ Box w n a) :
    p⁻¹*q ∈ D G n := by
  obtain ⟨u,hu,rfl⟩ := hp'
  obtain ⟨v,hv,rfl⟩ := hq
  letI : (D G n).Normal := derivedSeries_normal G n
  have he (t : Idx w → G) (ht : ∀ j, (a j)⁻¹ * t j ∈ D G n) :
      QuotientGroup.mk' (D G n) (ev w t) = QuotientGroup.mk' (D G n) (ev w a) := by
    rw [ev_map, ev_map]
    exact congrArg (ev w) (funext fun j => (QuotientGroup.eq.mpr (ht j)).symm)
  exact QuotientGroup.eq.mp ((he u hu).trans (he v hv).symm)

theorem box_replace (w : Word) (n : ℕ) (x y : Idx w → G) (i : Idx w)
    (hi : y i ∈ D G n) (ho : ∀ j, j ≠ i → y j = x j)
    (P : G → Prop) (hm : ∀ a b, P a → P b → P (a*b))
    (hc : ∀ a d, P a → d ∈ D G n → P (cj a d))
    (hp : ∀ p ∈ Box w n x, ∀ q ∈ Box w n x, P (p⁻¹*q)) : P (ev w y) := by
  induction w generalizing P with
  | var =>
    cases i
    have h : (x ()) * y () ∈ Box .var n x :=
      ⟨fun _ => x () * y (), by rintro ⟨⟩; simpa using hi,rfl⟩
    have he := hp _ (box_self x n) _ h
    simpa [ev] using he
  | br l r ih ij =>
    let a := fun j : Idx l => x (.inl j)
    let b := fun j : Idx r => x (.inr j)
    rw [ev]
    cases i with
    | inl i =>
      have e : (fun j : Idx r => y (.inr j)) = b := funext fun j => ho _ (by simp)
      rw [e]
      have hh := ih a (fun j => y (.inl j)) i hi (fun j h => ho _ (fun eq => h (Sum.inl.inj eq)))
        (fun d => d ∈ D G n ∧ ∀ g ∈ D G n, P (cp (cj d g) (ev r b)))
      suffices h : ∀ g ∈ D G n, P (cp (cj (ev l (fun j => y (.inl j))) g) (ev r b)) by
        simpa [cj] using h 1 (one_mem _)
      refine (hh ?_ ?_ ?_).2
      · intro d f hd hf; refine ⟨mul_mem hd.1 hf.1,fun g hg => ?_⟩
        rw [cj_mul,cp_mul]
        exact hm _ _ (hc _ _ (hd.2 g hg) (cjD hf.1 _)) (hf.2 g hg)
      · intro d f hd hf; refine ⟨cjD hd.1 _,fun g hg => ?_⟩
        rw [cj_cj]; exact hd.2 _ (mul_mem hf hg)
      · intro p hp' q hq
        have hd : p⁻¹*q ∈ D G n := box_diff hp' hq
        refine ⟨hd,fun g hg => ?_⟩
        let z := cj p g
        let d := cj (p⁻¹*q) g
        have hz : z ∈ Box l n a := box_cj hp' hg
        have hd' : z*d ∈ Box l n a := by
          unfold z d; rw [← cj_mul,mul_inv_cancel_left]; exact box_cj hq hg
        have h := hp _ (box_cj (box_pair (x := x) hz (box_self b n)) (cjD hd g)) _
          (box_pair (x := x) hd' (box_self b n))
        rw [cp_mul,inv_mul_cancel_left] at h
        exact h
    | inr i =>
      have e : (fun j : Idx l => y (.inl j)) = a := funext fun j => ho _ (by simp)
      rw [e]
      have hh := ij b (fun j => y (.inr j)) i hi (fun j h => ho _ (fun eq => h (Sum.inr.inj eq)))
        (fun d => d ∈ D G n ∧ ∀ g ∈ D G n, P (cp (ev l a) (cj d g)))
      suffices h : ∀ g ∈ D G n, P (cp (ev l a) (cj (ev r (fun j => y (.inr j))) g)) by
        simpa [cj] using h 1 (one_mem _)
      refine (hh ?_ ?_ ?_).2
      · intro d f hd hf; refine ⟨mul_mem hd.1 hf.1,fun g hg => ?_⟩
        have eq (x y z : G) : cp x (y*z) = cp x z * cj (cp x y) z := by unfold cp cj; group
        rw [cj_mul,eq]
        exact hm _ _ (hf.2 g hg) (hc _ _ (hd.2 g hg) (cjD hf.1 _))
      · intro d f hd hf; refine ⟨cjD hd.1 _,fun g hg => ?_⟩
        rw [cj_cj]; exact hd.2 _ (mul_mem hf hg)
      · intro p hp' q hq
        have hd : p⁻¹*q ∈ D G n := box_diff hp' hq
        refine ⟨hd,fun g hg => ?_⟩
        let z := cj p g
        let d := cj (p⁻¹*q) g
        have hz : z ∈ Box r n b := box_cj hp' hg
        have hd' : z*d ∈ Box r n b := by
          unfold z d; rw [← cj_mul,mul_inv_cancel_left]; exact box_cj hq hg
        have hy := box_cj (box_pair (x := x) (box_self a n) hz) (cjD hd g)
        have hy' := box_pair (x := x) (box_self a n) hd'
        have left (j k : G) (hj : j ∈ Box (.br l r) n x) (hk : k ∈ Box (.br l r) n x) :
            P (k*j⁻¹) := by
          have de : k*j⁻¹ ∈ D G n := by
            have dd := cjD (box_diff hj hk) j⁻¹
            simpa [cj,mul_assoc] using dd
          have hh' := hm _ _ (hp _ hj _ hk) (hp _ hj _ (box_cj hj de))
          have he : j⁻¹*k * (j⁻¹*cj j (k*j⁻¹)) = k*j⁻¹ := by unfold cj; group
          rwa [he] at hh'
        have h := left _ _ hy hy'
        have eq (x y z : G) : cp x (y*z) = cp x z * cj (cp x y) z := by unfold cp cj; group
        rw [eq,mul_inv_cancel_right] at h
        exact h

end K2198
