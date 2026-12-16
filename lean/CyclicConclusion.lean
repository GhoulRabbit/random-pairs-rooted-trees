import TreePair

/-! The infinite conclusion for the cyclic tree, conditional only on the
finite first-moment bound in the paper. -/
namespace Alternating
open Filter Topology MeasureTheory
open scoped ENNReal
attribute [local instance] treeMetric compactTree groupTopology viewFinite

variable {p : ℕ} [NeZero p] [Fact (1 < p)]

omit [Fact (1 < p)] in
theorem polynomial_density (hp : Nat.Prime p) (G : Subgroup (W p))
    {C : ℝ} (hC : 0 < C) (k : ℕ)
    (h : ∀ᶠ n in atTop, (cost p n : ℝ) - logOrder G n ≤ C * (n+1 : ℝ)^k) :
    Tendsto (density G) atTop (𝓝 1) := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt k
    (show (1 : ℝ) < p by exact_mod_cast hp.one_lt)).const_mul ((C * 2^k) * p)
  rw [mul_zero] at ht
  have hl := (tendsto_const_nhds (x := (1:ℝ))).sub ht
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_
    (Eventually.of_forall (density_le hp G))
  filter_upwards [h,eventually_ge_atTop 1] with n hm hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcost : (0 : ℝ) < cost p n := by exact_mod_cast (hn.trans (cost_le hp.one_lt n))
  have hpoly : (cost p n : ℝ) - logOrder G n ≤ C * (2 * n : ℝ)^k :=
    hm.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (show (n+1 : ℝ) ≤ 2 * n by linarith) k) hC.le)
  have aux : p^n ≤ p * cost p n := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have eq : cost p (m+1) = cost p m + p^m := Finset.sum_range_succ _ _
    rw [pow_succ',Nat.succ_eq_add_one,eq]
    exact Nat.mul_le_mul_left p (Nat.le_add_left _ _)
  have aux' : (p : ℝ)^n ≤ p * (cost p n : ℝ) := by exact_mod_cast aux
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have ht' : ((cost p n : ℝ) - logOrder G n) / cost p n ≤
      C * 2^k * p * ((n:ℝ)^k / (p : ℝ)^n) := by
    refine (div_le_div_of_nonneg_right hpoly hcost.le).trans ?_
    rw [← mul_div_assoc,mul_pow]
    apply (div_le_div_iff₀ hcost (by positivity : 0 < (p : ℝ)^n)).mpr
    calc
      _ ≤ C * (2^k * (n:ℝ)^k) * (p * (cost p n : ℝ)) :=
        mul_le_mul_of_nonneg_left aux' (by positivity)
      _ = _ := by ring
  rw [sub_div,div_self hcost.ne'] at ht'
  exact sub_le_comm.mp ht'

variable [MeasurableSpace (W p)] [BorelSpace (W p)]

theorem cyclic_from_average (hp : Nat.Prime p) {C : ℝ} (hC : 0 < C) (k : ℕ)
    (finiteBound : ∀ n, ∑ y, finiteDefect p n y ≤
      (Nat.card (View p n × View p n) : ℝ) * (C * (n+1 : ℝ)^k)) :
    ∀ᵐ x ∂((uniformTree p).prod (uniformTree p)),
      Tendsto (density (pairGroup x)) atTop (𝓝 1) ∧
        dimH (pairGroup x : Set (W p)) = 1 := by
  have h := ProjectivePairs.polynomial_ae (restrictPair p) (pair_level (p:=p))
    (finiteDefect p) (fun _ _ => Nat.cast_nonneg _) hC k finiteBound
  filter_upwards [h] with x hx
  have ht := polynomial_density hp (pairGroup x) hC (k+2)
    (by simpa only [pair_defect hp] using hx)
  refine ⟨ht,?_⟩
  rw [subgroup_dimension hp (pairGroup x) (Subgroup.isClosed_topologicalClosure _),
    dimension,ht.liminf_eq,ENNReal.ofReal_one]
end Alternating

#print axioms Alternating.polynomial_density
#print axioms Alternating.cyclic_from_average
