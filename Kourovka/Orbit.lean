import Kourovka.Tree

/-! Prove finiteness of a conjugacy class covered by finitely many cyclic subgroups by comparing
exponents along a conjugation orbit. -/

namespace K2198
universe u
variable {G : Type u} [Group G]
open Subgroup
open scoped BigOperators


def orbit (x : G) : Set G := Set.range (cj x)

theorem cj_zpow (x g : G) (m : ℤ) : cj (x ^ m) g = (cj x g) ^ m := by
  simpa [MulAut.conj_apply,cj] using map_zpow (MulAut.conj g⁻¹) x m

omit [Group G] in
theorem repeat_color {S : Set G} (fs : S.Finite) (z : ℕ → G) (hz : ∀ i, z i ∈ S)
    (a : ℕ → ℕ) : ∃ i j, i < j ∧ z i = z j ∧ a i ≤ a j := by
  classical
  obtain ⟨b,hb⟩ : ∃ b ∈ S, {i | z i = b}.Infinite := by
    by_contra! h
    have ff : (⋃ b ∈ S, {i | z i = b}).Finite := fs.biUnion (fun b hb => Classical.byContradiction (h b hb))
    exact Set.infinite_univ (ff.subset (fun i _ => Set.mem_iUnion₂.mpr ⟨z i,hz i,rfl⟩))
  obtain ⟨bS,hI⟩ := hb
  let P := fun t => ∃ i, z i = b ∧ a i = t
  have ex : ∃ t, P t := by
    obtain ⟨i,hi⟩ := hI.nonempty
    exact ⟨a i,i,hi,rfl⟩
  obtain ⟨i,hi,he⟩ := Nat.find_spec ex
  obtain ⟨j,hj,hij⟩ := hI.exists_gt i
  exact ⟨i,j,hij,hi.trans (Eq.symm hj), he.symm ▸ Nat.find_min' ex ⟨j,hj,rfl⟩⟩

theorem chain_pow {x h : G} {m n : ℤ} (e : cj x h ^ n = x ^ m) (i k : ℕ) :
    cj x (h ^ (i+k)) ^ (n ^ k) = cj x (h ^ i) ^ (m ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step : cj x (h ^ (i+k+1)) ^ n = cj x (h ^ (i+k)) ^ m := by
      rw [pow_succ',← cj_cj,← cj_zpow,e,cj_zpow]
    rw [← Nat.add_assoc,pow_succ' n,zpow_mul,step,← zpow_mul,mul_comm m,
      zpow_mul,ih,← zpow_mul,pow_succ]

theorem no_shrink {x h : G} {m n : ℤ} (cov : Covered (orbit x))
    (inf : ¬IsOfFinOrder x) (e : cj x h ^ n = x ^ m) (lt : m.natAbs < n.natAbs) : False := by
  classical
  obtain ⟨S,fs,hs⟩ := cov
  have ex (i : ℕ) : ∃ z ∈ S, ∃ a : ℤ, z ^ a = cj x (h^i) := hs _ ⟨_,rfl⟩
  choose z hz a ha using ex
  obtain ⟨i,j,ltij,hz',ha'⟩ := repeat_color fs z hz (fun i => (a i).natAbs)
  have fi : ¬IsOfFinOrder (cj x (h^i)) := by
    rintro hfin
    obtain ⟨b,hb,he⟩ := isOfFinOrder_iff_zpow_eq_one.mp hfin
    rw [← cj_zpow] at he
    exact inf (isOfFinOrder_iff_zpow_eq_one.mpr ⟨b,hb,by
      simpa [← cj_cj,cj,mul_assoc] using congrArg (fun t => h^i * t * (h^i)⁻¹) he⟩)
  have zi : ¬IsOfFinOrder (z i) := fun hf => fi ((ha i) ▸ hf.zpow)
  have ai : 0 < (a i).natAbs := by
    by_contra! ht
    have hi : a i = 0 := by omega
    apply fi
    rw [← ha,hi,zpow_zero]
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1,by decide,by simp⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le ltij.le
  have kn : k ≠ 0 := by omega
  have eq := chain_pow e i k
  rw [← hk,← ha,← ha,← hz',← zpow_mul,← zpow_mul] at eq
  have ee := congrArg Int.natAbs (injective_zpow_iff_not_isOfFinOrder.mpr zi eq)
  simp only [Int.natAbs_mul,Int.natAbs_pow] at ee
  exact (ne_of_lt (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ lt (Nat.zero_le _) kn) ai) (Nat.mul_le_mul_right _ ha'))) ee.symm

theorem orbit_cov {x y : G} (cov : Covered (orbit x)) (hy : y ∈ orbit x) :
    Covered (orbit y) := by
  obtain ⟨a,rfl⟩ := hy
  obtain ⟨S,fs,hs⟩ := cov
  refine ⟨S,fs,?_⟩
  rintro _ ⟨b,rfl⟩
  exact hs _ ⟨a*b,(cj_cj _ _ _).symm⟩

theorem exp_bound {x z : G} (cov : Covered (orbit x)) (inf : ¬IsOfFinOrder z)
    {a b : ℤ} (ha : z ^ a ∈ orbit x) (hb : z ^ b ∈ orbit x) : b.natAbs ≤ a.natAbs := by
  by_contra! lt
  have fi : ¬IsOfFinOrder (z ^ b) := by
    intro h
    obtain ⟨c,hc,he⟩ := isOfFinOrder_iff_zpow_eq_one.mp h
    exact inf (isOfFinOrder_iff_zpow_eq_one.mpr
      ⟨b*c,mul_ne_zero (by omega) hc,by rw [zpow_mul,he]⟩)
  have cov' := orbit_cov cov hb
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  apply no_shrink (h := v⁻¹*u) cov' fi _ lt
  have e : cj (z^b) (v⁻¹*u) = z^a := by rw [← hv,cj_cj,← mul_assoc,mul_inv_cancel,one_mul,hu]
  rw [e,← zpow_mul,← zpow_mul,mul_comm]

theorem orbit_finite {x : G} (cov : Covered (orbit x)) : (orbit x).Finite := by
  classical
  obtain ⟨S,fs,hs⟩ := id cov
  let T := fun z : G => orbit x ∩ (zpowers z : Set G)
  have ft (z : G) (_ : z ∈ S) : (T z).Finite := by
    by_cases hz : IsOfFinOrder z
    · exact hz.finite_zpowers.subset Set.inter_subset_right
    by_cases he : (T z).Nonempty
    · obtain ⟨y,hy,hy'⟩ := he
      obtain ⟨a,rfl⟩ := mem_zpowers_iff.mp hy'
      apply (Set.finite_singleton (z ^ (-a))).insert (z ^ a) |>.subset
      rintro t ⟨ht,ht'⟩
      obtain ⟨b,rfl⟩ := mem_zpowers_iff.mp ht'
      have eq := le_antisymm (exp_bound cov hz hy ht) (exp_bound cov hz ht hy)
      rcases Int.natAbs_eq_natAbs_iff.mp eq with e|e <;> simp [e]
    · rw [Set.not_nonempty_iff_eq_empty.mp he]; exact Set.finite_empty
  apply (fs.biUnion ft).subset
  intro y hy
  obtain ⟨z,hz,e⟩ := hs y hy
  exact Set.mem_iUnion₂.mpr ⟨z,hz,hy,e⟩

end K2198
