import Mathlib.Data.Nat.Log
import Orders
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp

/-! Dimension in the level filtration, via orders of the finite images. -/
namespace Alternating
open Filter Topology
variable {p : ℕ}

noncomputable def logOrder (H : Subgroup (W p)) (n : ℕ) :=
  Nat.log p (Nat.card (imageAt n H))

theorem order_exact [NeZero p] (hp : Nat.Prime p) (H : Subgroup (W p)) (n : ℕ) :
    Nat.card (imageAt n H) = p ^ logOrder H n ∧ logOrder H n ≤ cost p n := by
  have sub : imageAt n H ≤ imageAt n (⊤ : Subgroup (W p)) := Subgroup.map_mono le_top
  have h := Subgroup.card_dvd_of_le sub
  rw [full_order] at h
  obtain ⟨e,he,u⟩ := (Nat.dvd_prime_pow hp).mp h
  unfold logOrder
  rw [u,Nat.log_pow hp.one_lt]
  exact ⟨rfl,he⟩

noncomputable def density (H : Subgroup (W p)) (n : ℕ) : ℝ :=
  (logOrder H n : ℝ) / (cost p n : ℝ)

noncomputable def dimension (H : Subgroup (W p)) := liminf (density H) atTop

theorem density_nonneg (H : Subgroup (W p)) (n : ℕ) : 0 ≤ density H n := by
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem density_le [NeZero p] (hp : Nat.Prime p) (H : Subgroup (W p)) (n : ℕ) :
    density H n ≤ 1 := by
  have h : (logOrder H n : ℝ) ≤ (cost p n : ℝ) := by exact_mod_cast (order_exact hp H n).2
  exact div_le_one_of_le₀ h (Nat.cast_nonneg _)

end Alternating

#print axioms Alternating.order_exact
#print axioms Alternating.density_nonneg
#print axioms Alternating.density_le
