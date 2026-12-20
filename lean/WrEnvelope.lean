import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range

/-! Exact optimization of the intermediate projection bound.
The indices in this file start at zero. -/
namespace WreathRank
open Finset

def excess (L q : ℕ) (w : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range L \ range q, w i

theorem clipped_upper (L q : ℕ) (w : ℕ → ℕ) (a : ℕ) :
    (∑ i ∈ range L, min (w i) a) ≤ q*a + excess L q w := by
  by_cases hq : q ≤ L
  · rw [← sum_sdiff (range_mono hq), add_comm]
    apply Nat.add_le_add
    · calc
        _ ≤ ∑ _i ∈ range q, a := sum_le_sum (fun _ _ => min_le_right _ _)
        _ = q*a := by simp
    · exact sum_le_sum (fun _ _ => min_le_left _ _)
  · calc
      _ ≤ ∑ _i ∈ range L, a := sum_le_sum (fun _ _ => min_le_right _ _)
      _ = L*a := by simp
      _ ≤ q*a := Nat.mul_le_mul_right a (le_of_not_ge hq)
      _ ≤ _ := Nat.le_add_right _ _

theorem clipped_attained (L q : ℕ) (w : ℕ → ℕ)
    (hw : ∀ i j, i ≤ j → j < L → w j ≤ w i) :
    ∃ a ∈ insert 0 ((range L).image w),
      (∑ i ∈ range L, min (w i) a) = q*a + excess L q w := by
  by_cases hq : q < L
  · refine ⟨w q, mem_insert_of_mem (mem_image_of_mem w (mem_range.mpr hq)), ?_⟩
    rw [← sum_sdiff (range_mono hq.le),add_comm]
    apply congrArg₂ (· + ·)
    · calc
        _ = ∑ _i ∈ range q, w q :=
          sum_congr rfl (fun i hi => min_eq_right (hw i q (mem_range.mp hi).le hq))
        _ = q * w q := by simp
    · exact sum_congr rfl (fun i hi => min_eq_left (hw q i
        (le_of_not_gt (fun lt => (mem_sdiff.mp hi).2 (mem_range.mpr lt)))
        (mem_range.mp (mem_sdiff.mp hi).1)))
  · have h : range L \ range q = ∅ := sdiff_eq_empty_iff_subset.mpr (range_mono (le_of_not_gt hq))
    exact ⟨0,mem_insert_self _ _,by simp [excess,h]⟩

theorem exact_envelope (L q B D : ℕ) (w : ℕ → ℕ)
    (hw : ∀ i j, i ≤ j → j < L → w j ≤ w i)
    (bound : ∀ a ∈ insert 0 ((range L).image w),
      B + (∑ i ∈ range L, min (w i) a) ≤ D + q*a) :
    B + excess L q w ≤ D := by
  obtain ⟨a,ha,eq⟩ := clipped_attained L q w hw
  have b := bound _ ha
  rw [eq, add_comm (q*a), ← add_assoc] at b
  exact Nat.le_of_add_le_add_right b

end WreathRank

#print axioms WreathRank.clipped_upper
#print axioms WreathRank.clipped_attained
#print axioms WreathRank.exact_envelope
