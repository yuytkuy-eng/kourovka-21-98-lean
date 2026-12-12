import Kourovka.Maps

/-! Pass from the two children to their commutators and derive invariance under conjugation at the
maximal depth. -/

namespace K2198
universe u
variable {G : Type u} [Group G]
open Subgroup
open scoped BigOperators

variable {l r w : Word}
abbrev kl (k : Idx (.br l r) → ℕ) : Idx l → ℕ := fun j => k (.inl j)
abbrev kr (k : Idx (.br l r) → ℕ) : Idx r → ℕ := fun j => k (.inr j)
theorem pairX {k : Idx (.br l r) → ℕ} {a b : G}
    (ha : a ∈ X G l (kl k)) (hb : b ∈ X G r (kr k)) : cp a b ∈ X G (.br l r) k := by
  obtain ⟨x,hx,rfl⟩ := ha
  obtain ⟨y,hy,rfl⟩ := hb
  exact ⟨Sum.elim x y,by rintro (i|i); exact hx i; exact hy i,rfl⟩

theorem lift_cp {A : Subgroup G} [hA : A.Normal] {S : Set G} {b : G}
    (h : ∀ x ∈ S, cp x b ∈ A) (a) (ha : a ∈ closure S) : cp a b ∈ A := by
  induction ha using closure_induction with
  | mem x hx => exact h _ hx
  | one => rw [one_cp]; exact A.one_mem
  | mul x y _ _ ix iy => rw [cp_mul]; exact mul_mem (hA.conj_mem' _ ix _) iy
  | inv x _ ix =>
    rw [show cp x⁻¹ b = cj (cp x b)⁻¹ x⁻¹ by unfold cp cj; group]
    exact hA.conj_mem' _ (inv_mem ix) _

theorem pairU {k : Idx (.br l r) → ℕ} {a b : G}
    (ha : a ∈ U G l (kl k)) (hb : b ∈ U G r (kr k)) :
    cp a b ∈ U G (.br l r) k := by
  apply lift_cp _ a ha
  intro x hx
  rw [cp_rev,inv_mem_iff]
  apply lift_cp _ b hb
  intro y hy
  rw [cp_rev,inv_mem_iff]
  exact subset_closure (pairX hx hy)

theorem left_up (k : Idx (.br l r) → ℕ) (i : Idx l) (t : ℕ) :
    kl (up k (.inl i) t) = up (kl k) i t ∧ kr (up k (.inl i) t) = kr k := by
  classical
  constructor
  · funext j
    by_cases h : j = i
    · subst j; exact (up_eq k (.inl i) t).trans (up_eq (kl k) i t).symm
    · exact (up_ne (show (Sum.inl j : Idx (.br l r)) ≠ .inl i from
        fun e => h (Sum.inl.inj e)) k t).trans (up_ne h (kl k) t).symm
  · funext j; exact up_ne (show (Sum.inr j : Idx (.br l r)) ≠ .inl i by simp) k t

theorem right_up (k : Idx (.br l r) → ℕ) (i : Idx r) (t : ℕ) :
    kl (up k (.inr i) t) = kl k ∧ kr (up k (.inr i) t) = up (kr k) i t := by
  classical
  constructor
  · funext j; exact up_ne (show (Sum.inl j : Idx (.br l r)) ≠ .inr i by simp) k t
  · funext j
    by_cases h : j = i
    · subst j; exact (up_eq k (.inr i) t).trans (up_eq (kr k) i t).symm
    · exact (up_ne (show (Sum.inr j : Idx (.br l r)) ≠ .inr i from
        fun e => h (Sum.inr.inj e)) k t).trans (up_ne h (kr k) t).symm

def Quiet (w : Word) (k : Idx w → ℕ) (m : ℕ) (f : G → V) :=
  ∀ i t, m ≤ t → k i < t → ∀ g ∈ U G w (up k i t), f g = 0

theorem Quiet.inv_by {k : Idx w → ℕ} {m : ℕ} {f : G → V}
    (q : Quiet w k m f) (hf : AddOn (U G w k) f) (hm : ∀ j, k j ≤ m)
    {b} (hb : b ∈ D G m) : ∀ g ∈ U G w k, f (cj g b) = f g := by
  have cn : Closed (U G w k) (fun g => f (cj g b) = f g) := by
    let N := Unorm G w k
    have sub (x) (hx : x ∈ U G w k) : cj x b ∈ U G w k := N.conj_mem' _ hx _
    constructor
    · simp [cj]
    · intro x hx y hy ex ey
      rw [cj_mul,hf _ (sub x hx) _ (sub y hy),hf _ hx _ hy,ex,ey]
    · intro x hx ex
      rw [cj_inv,hf.inv (sub x hx),hf.inv hx,ex]
  apply cn.all
  rintro _ ⟨v,hv,rfl⟩
  let d := fun j => if k j < m then m else m+1
  have hlt (j) : k j < d j := by unfold d; have := hm j; split <;> omega
  have hx (j) (_ : v j ≠ cj (v j) b) : (v j)⁻¹ * cj (v j) b ∈ D G (d j) := by
    unfold d
    rw [show (v j)⁻¹ * cj (v j) b = cp (v j) b by simp [cj,cp,mul_assoc]]
    split
    · rw [cp_rev,inv_mem_iff]; exact cp_keep _ hb (fun _ h => cjD h _)
    · next h =>
      have eq : k j = m := by have := hm j; omega
      exact cpD (show v j ∈ D G m by rw [← eq]; exact hv j) hb
  have he := diff_all hv (y := fun j => cj (v j) b) (fun j => cjD (hv j) b)
    d hx hf.zeroClosed.sub
    (fun j _ a ha => ⟨upmono (hlt j).le ha,q j _ (by unfold d; split <;> omega) (hlt j) a ha⟩)
  rw [ev_cj] at he
  have hz : f ((ev w v)⁻¹ * cj (ev w v) b) = 0 := he.2
  have h := gen hv
  have hh : cj (ev w v) b ∈ U G w k := (Unorm G w k).conj_mem' _ h b
  rw [hf _ (inv_mem h) _ hh,hf.inv h,neg_add_eq_zero] at hz
  exact hz.symm

end K2198
