import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Polynomial losses on finite quotients give almost sure polynomial losses.
There is no independence assumption between different quotients. -/
namespace ProjectivePairs
open Filter MeasureTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem count_tail {Q : Type*} [Fintype Q] [Nonempty Q] (π : Ω → Q)
    (hπ : ∀ y, μ (π ⁻¹' {y}) = (Nat.card Q : ℝ≥0∞)⁻¹)
    (d : Q → ℝ) (hd : ∀ y, 0 ≤ d y) {L t : ℝ} (hL : 0 < L) (ht : 0 < t)
    (hav : ∑ y, d y ≤ (Nat.card Q : ℝ) * L) :
    μ {x | L * t < d (π x)} ≤ ENNReal.ofReal (1 / t) := by
  classical
  let B := Finset.univ.filter fun y => L * t < d y
  have card : (B.card : ℝ) * (L * t) ≤ (Nat.card Q : ℝ) * L := by
    calc
      _ = ∑ _y ∈ B, L * t := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ∑ y ∈ B, d y :=
        Finset.sum_le_sum (fun y hy => (Finset.mem_filter.mp hy).2.le)
      _ ≤ ∑ y, d y := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun y _ _ => hd y)
      _ ≤ _ := hav
  have hQ : (0 : ℝ) < Nat.card Q := by
    exact_mod_cast Nat.card_pos
  have ratio : (B.card : ℝ) / (Nat.card Q : ℝ) ≤ 1 / t := by
    apply (div_le_div_iff₀ hQ ht).mpr
    exact le_of_mul_le_mul_right (by simpa only [one_mul,mul_one,mul_assoc,mul_comm,mul_left_comm] using card) hL
  have sub : {x | L * t < d (π x)} ⊆ ⋃ y ∈ B, π ⁻¹' {y} := by
    intro x hx
    exact Set.mem_iUnion₂.mpr ⟨π x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩
  refine (measure_mono sub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  apply le_trans _ (ENNReal.ofReal_le_ofReal ratio)
  rw [ENNReal.ofReal_div_of_pos hQ,ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
  simp only [hπ,Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv,le_refl]

theorem polynomial_ae {Q : ℕ → Type*} [∀ n, Fintype (Q n)] [∀ n, Nonempty (Q n)]
    (π : (n : ℕ) → Ω → Q n) (hπ : ∀ n y, μ (π n ⁻¹' {y}) = (Nat.card (Q n) : ℝ≥0∞)⁻¹)
    (d : (n : ℕ) → Q n → ℝ) (hd : ∀ n y, 0 ≤ d n y)
    {C : ℝ} (hC : 0 < C) (k : ℕ)
    (hav : ∀ n, ∑ y, d n y ≤ (Nat.card (Q n) : ℝ) * (C * (n+1 : ℝ)^k)) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, d n (π n x) ≤ C * (n+1 : ℝ)^(k+2) := by
  let S (n : ℕ) := {x | C * (n+1 : ℝ)^(k+2) < d n (π n x)}
  have hs : Summable (fun n : ℕ => 1 / (n+1 : ℝ)^2) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  have hm : ∑' n, μ (S n) ≠ ⊤ := by
    have h : ∑' n, μ (S n) ≤ ∑' n : ℕ, ENNReal.ofReal (1 / (n+1 : ℝ)^2) := by
      apply ENNReal.tsum_le_tsum
      intro n
      simpa only [S,pow_add,← mul_assoc] using
        count_tail (π n) (hπ n) (d n) (hd n) (by positivity : 0 < C * (n+1 : ℝ)^k)
          (by positivity : 0 < (n+1 : ℝ)^2) (hav n)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs] at h
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  filter_upwards [ae_eventually_not_mem hm] with x hx
  filter_upwards [hx] with n hn
  exact le_of_not_gt hn
end ProjectivePairs

#print axioms ProjectivePairs.count_tail
#print axioms ProjectivePairs.polynomial_ae
