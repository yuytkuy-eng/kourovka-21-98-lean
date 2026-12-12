import Kourovka.Maps

/-! Analyze when the conjugation action on a crossed homomorphism is trivial on a normal
subgroup. -/

namespace K2198
universe u
variable {G : Type u} [Group G]
open Subgroup
open scoped BigOperators

variable {w : Word} {k : Idx w → ℕ} {L : Finset Dir}
variable {A : Subgroup G} {c : G → G → V}

def Fixed (A : Subgroup G) (c : G → G → V) (b : G) :=
  (∀ x ∈ A, ∀ a, c x (cj a b) = c x a) ∧
  (∀ x ∈ A, ∀ a, c b (cj a x) = c b a)

theorem fix_closed (h : Cross A c) : Closed A (Fixed A c) where
  one := by constructor <;> intros <;> simp [cj,h.one]
  mul := by
    intro x hx y hy e f; constructor
    · intro g hg a; rw [← cj_cj,f.1 _ hg,e.1 _ hg]
    · intro g hg a
      rw [h _ hx _ hy,h _ hx _ hy,e.1 _ hy,e.1 _ hy,e.2 _ hg,f.2 _ hg]
  inv := by
    intro x hx e
    have hh (g) (hg : g ∈ A) (a : G) : c g (cj a x⁻¹) = c g a :=
      (stable A (c g)).inv _ hx (e.1 _ hg) a
    refine ⟨hh,?_⟩
    intro g hg a
    rw [h.inv hx,h.inv hx,hh _ hx,hh _ hx,e.2 _ hg]

theorem fix_first (h : Cross A c) (B : Subgroup G) [nb : B.Normal] :
    Closed A (fun y => ∀ b ∈ B, ∀ a, c y (cj a b) = c y a) where
  one := by intro b hb a; rw [h.one,h.one]
  mul := by
    intro x hx y hy e f b hb a
    rw [h _ hx _ hy,h _ hx _ hy,e b hb,← show cj (cj a x) (cj b x) = cj (cj a b) x from by
      unfold cj; group, f (cj b x) (nb.conj_mem' _ hb _)]
  inv := by
    intro x hx e b hb a
    rw [h.inv hx,h.inv hx,← show cj (cj a x⁻¹) (cj b x⁻¹) = cj (cj a b) x⁻¹ from by
      unfold cj; group,e (cj b x⁻¹) (nb.conj_mem' _ hb _)]

theorem fixed_of_line [IsSolvable G] (h : Cross (U G w k) c)
    (hc : ∀ g ∈ X G w k, ∃ l ∈ L, Lies l (c g))
    (B : Subgroup G) [nb : B.Normal] (le : B ≤ U G w k)
    (l : Dir) (hB : ∀ g ∈ B, Lies l (c g))
    (bad : ¬ ∀ g ∈ U G w k, Lies l (c g)) :
    ∀ b ∈ B, Fixed (U G w k) c b := by
  have hh : ∀ y ∈ U G w k, ∀ b ∈ B, ∀ a, c y (cj a b) = c y a := by
    apply (h.closed l).force (fix_first h B) _ bad
    intro y hy
    by_cases ey : Lies l (c y)
    · exact Or.inl ey
    right
    obtain ⟨j,_,hj⟩ := hc y hy
    have ne : j ≠ l := fun eq => ey (eq ▸ hj)
    intro b hb a
    have uy : y ∈ U G w k := subset_closure hy
    have eb : cj b y ∈ B := nb.conj_mem' _ hb _
    have e := h b (le hb) y uy a
    rw [show b*y = y*cj b y by unfold cj; group,h _ uy _ (le eb)] at e
    apply sub_eq_zero.mp
    apply sep ne
    · rw [map_sub,hj,hj,sub_zero]
    · have ht : c y (cj a b) - c y a = c (cj b y) (cj a y) - c b a := by
        exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm,← e,add_comm])
      rw [ht,map_sub,hB _ eb,hB _ hb,sub_zero]
  intro b hb
  refine ⟨fun x hx => hh x hx b hb,?_⟩
  apply (h.closed l).force (stable _ _) _ bad
  intro x hx
  by_cases he : Lies l (c x)
  · exact Or.inl he
  right
  have ux : x ∈ U G w k := subset_closure hx
  have ub := le hb
  let y := fun t : ℕ => b^t*x*(b^t)⁻¹
  have hy (t) : y t ∈ X G w k := by
    simpa [y,cj] using Xcj hx (b^t)⁻¹
  have hcj (t : ℕ) (a : G) : c b (cj a (y t)) = c b (cj a x) := by
    have ea : y t = x * (cj (b^t) x * (b^t)⁻¹) := by unfold y cj; group
    rw [ea,← cj_cj,hh b ub (cj (b^t) x * (b^t)⁻¹) (B.mul_mem (nb.conj_mem' _ (B.pow_mem hb t) _)
      (B.inv_mem (B.pow_mem hb t)))]
  have inc (t : ℕ) (a : G) :
      c (y (t+1)) a = c (y t) a + (c b a - c b (cj a x)) := by
    have uy : y t ∈ U G w k := subset_closure (hy _)
    have e := h (y (t+1)) (subset_closure (hy _)) b ub a
    rw [show y (t+1) * b = b * y t by unfold y; rw [pow_succ']; group,
      h b ub _ uy,hh _ uy b hb,hcj] at e
    rw [← add_sub_assoc,add_comm (c (y t) a),e,add_sub_cancel_right]
  intro a
  obtain ⟨a₀,ha₀⟩ := not_forall.mp he
  have test (p : G) (hp : cut l (c x p) ≠ 0) : c b (cj p x) = c b p := by
    have hh' (t) : InLines L (c (y t) p) := by
      obtain ⟨j,hj,hp'⟩ := hc _ (hy t); exact ⟨j,hj,hp' p⟩
    have pol (j) : Poly (fun t => cut j (c (y t) p)) := by
      apply Poly.step
      simp only [inc,map_add,add_sub_cancel_left]
      exact .const _
    obtain ⟨j,_,hj⟩ := line_path hh' pol
    have hz : cut j (c x p) = 0 := by simpa [y] using hj 0
    have ed := hj 1
    rw [show (1:ℕ) = 0+1 by rfl,inc,map_add,hj,zero_add] at ed
    have ej : j ≠ l := fun eq => hp (eq ▸ hz)
    exact (sub_eq_zero.mp (sep ej ed (by rw [map_sub,hB _ hb,hB _ hb,sub_zero]))).symm
  by_cases hp : cut l (c x a) = 0
  swap
  · exact test a hp
  have eh := test a₀ ha₀
  have hz (t : ℕ) : c (y t) a₀ = c x a₀ := by
    induction t with
    | zero => simp [y]
    | succ t ih => rw [inc,ih,eh,sub_self,add_zero]
  obtain ⟨j,_,hj⟩ := hc x hx
  have ne : j ≠ l := fun eq => he (eq ▸ hj)
  have chk : Lies j (c (y 1)) := by
    obtain ⟨m,_,hm⟩ := hc _ (hy 1)
    by_cases eq : j = m
    · exact eq.symm ▸ hm
    have e0 := sep eq (hj a₀) (show cut m (c x a₀) = 0 by rw [← hz 1]; exact hm _)
    exact (ha₀ (by rw [e0,map_zero])).elim
  have eq := chk a
  rw [show (1:ℕ) = 0+1 by rfl,inc,show y 0 = x by simp [y],map_add,hj,zero_add] at eq
  exact (sub_eq_zero.mp (sep ne eq (by rw [map_sub,hB _ hb,hB _ hb,sub_zero]))).symm

end K2198
