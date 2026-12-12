import Kourovka.Simultaneous

/-! Track iterated group differences of sequences along the derived
series. -/

namespace K2198
universe u
variable {G : Type u} [Group G]
open Subgroup
open scoped BigOperators

abbrev Seq (A : Type*) := ℕ → A
def shift (f : Seq G) : Seq G := fun i => f (i+1)
def delta (f : Seq G) : Seq G := f⁻¹ * shift f
def AllD (n : ℕ) (f : Seq G) := ∀ i, f i ∈ D G n
def Inc (n : ℕ) (f : Seq G) := AllD n (delta f)

variable {x y : Seq G} {n : ℕ}
theorem delta_mul (x y : Seq G) :
    delta (x*y) = cj (delta x) y * delta y := by
  ext i; change (x i * y i)⁻¹ * (x (i+1) * y (i+1)) =
    cj ((x i)⁻¹ * x (i+1)) (y i) * ((y i)⁻¹ * y (i+1))
  unfold cj; group
theorem delta_inv (x : Seq G) :
    delta x⁻¹ = cj (delta x)⁻¹ x⁻¹ := by
  ext i; change (x i)⁻¹⁻¹ * (x (i+1))⁻¹ = cj ((x i)⁻¹ * x (i+1))⁻¹ (x i)⁻¹
  unfold cj; group

theorem AllD.mul (h : AllD n x) (g : AllD n y) : AllD n (x*y) :=
  fun i => mul_mem (h i) (g i)
theorem AllD.inv (h : AllD n x) : AllD n x⁻¹ := fun i => inv_mem (h i)
theorem AllD.conj (h : AllD n x) (f : Seq G) : AllD n (cj x f) := fun i => cjD (h i) (f i)
theorem Inc.mul (h : Inc n x) (g : Inc n y) : Inc n (x*y) := by
  unfold Inc; rw [delta_mul]; exact (AllD.conj h _).mul g
theorem Inc.inv (h : Inc n x) : Inc n x⁻¹ := by
  unfold Inc; rw [delta_inv]; exact (AllD.inv h).conj _

theorem Inc.conj (hx : Inc (n+1) x) (hd : AllD n x) (hy : Inc n y) :
    Inc (n+1) (cj x y) := by
  intro i
  let a := cj (x i) (y i)
  let b := delta y i
  have ha : a ∈ D G n := cjD (hd i) _
  have eq : delta (cj x y) i = cp a b * cj (delta x i) (y (i+1)) := by
    change (cj (x i) (y i))⁻¹ * cj (x (i+1)) (y (i+1)) =
      cp (cj (x i) (y i)) ((y i)⁻¹ * y (i+1)) * cj ((x i)⁻¹ * x (i+1)) (y (i+1))
    unfold cp cj; group
  rw [eq]; exact mul_mem (cpD ha (hy i)) (cjD (hx i) _)

theorem const_inc (n : ℕ) (a : G) : Inc n (fun _ => a) := by
  intro i; change a⁻¹ * a ∈ D G n; rw [inv_mul_cancel]; exact one_mem _

def jets (G : Type u) [Group G] (n : ℕ) : Subgroup (Seq G) where
  carrier := {x | Inc n x ∧ Inc (n+1) (delta x)}
  one_mem' := by
    have e : delta (1 : Seq G) = 1 := by ext; simp [delta,shift]
    exact ⟨const_inc n 1, by rw [e]; exact const_inc _ 1⟩
  mul_mem' := by
    intro x y hx hy
    refine ⟨Inc.mul hx.1 hy.1,?_⟩
    rw [delta_mul]
    exact (Inc.conj hx.2 hx.1 hy.1).mul hy.2
  inv_mem' := by
    intro x hx; refine ⟨Inc.inv hx.1,?_⟩
    rw [delta_inv]
    exact Inc.conj (Inc.inv hx.2) (AllD.inv hx.1) (Inc.inv hx.1)

theorem jet_shift (h : x ∈ jets G n) : shift x ∈ jets G n :=
  ⟨fun i => h.1 (i+1),fun i => h.2 (i+1)⟩
theorem jet_delta (h : x ∈ jets G n) : delta x ∈ jets G n :=
  mul_mem (inv_mem h) (jet_shift h)

theorem jet_path (a : G) {b : G} (hb : b ∈ D G n) :
    (fun t : ℕ => a * b ^ t) ∈ jets G n := by
  have e : delta (fun t : ℕ => a * b^t) = fun _ => b := by
    ext i; change (a*b^i)⁻¹ * (a*b^(i+1)) = b; rw [pow_succ]; group
  constructor
  · unfold Inc; rw [e]; exact fun _ => hb
  · rw [e]; exact const_inc _ _

def Weight (n : ℕ) (d : ℕ) (f : Seq G) :=
  f ∈ jets G n ∧ (d < 2 → AllD n f) ∧ (d = 0 → Inc (n+1) f)
theorem Weight.conj {d : ℕ} (h : Weight n d x) (hy : y ∈ jets G n) :
    Weight n d (cj x y) :=
  ⟨mul_mem (mul_mem (inv_mem hy) h.1) hy,fun e => (h.2.1 e).conj _,
    fun e => Inc.conj (h.2.2 e) (h.2.1 (by omega)) hy.1⟩
theorem Weight.shifted {d : ℕ} (h : Weight n d x) : Weight n d (shift x) :=
  ⟨jet_shift h.1,fun e i => h.2.1 e (i+1),fun e i => h.2.2 e (i+1)⟩
theorem Weight.drop {d : ℕ} (h : Weight n d x) : Weight n (d-1) (delta x) :=
  ⟨jet_delta h.1,fun _ => h.1.1, fun _ => h.1.2⟩

theorem ev_seq (w : Word) (x : Idx w → Seq G) (t : ℕ) :
    ev w x t = ev w (fun i => x i t) := by
  induction w with
  | var => rfl
  | br l r hl hr =>
    rw [ev, ev]
    change cp (ev l (fun i => x (.inl i)) t) (ev r (fun i => x (.inr i)) t) = _
    rw [hl, hr]

end K2198
