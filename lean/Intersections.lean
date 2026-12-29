import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Data.Finset.Card

/-! Local sections that kill one other coordinate can be combined at logarithmic depth. -/
namespace Forest

variable {I F U : Type*} [Group F] [Group U]

def simultaneous (K : I → Subgroup F) (s : Finset I) : Subgroup F where
  carrier := {x | ∀ i ∈ s, x ∈ K i}
  one_mem' i _ := (K i).one_mem
  mul_mem' hx hy i h := (K i).mul_mem (hx i h) (hy i h)
  inv_mem' hx i h := (K i).inv_mem (hx i h)

theorem balanced (K : I → Subgroup F) [∀ i, (K i).Normal] (f : F →* U)
    (C : ℕ → Subgroup U) (step : ∀ t, C (t+2) ≤ ⁅C t,C t⁆)
    (t : ℕ) (alone : C t ≤ (⊤ : Subgroup F).map f)
    (one : ∀ i, C t ≤ (K i).map f) (q : ℕ)
    (s : Finset I) (small : s.card ≤ 2^q) :
    C (t+2*q) ≤ (simultaneous K s).map f := by
  classical
  induction q generalizing s with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    by_cases h : s.Nonempty
    · obtain ⟨i,hi⟩ := h
      refine (one i).trans (Subgroup.map_mono ?_)
      intro x hx j hj
      have eq := Finset.card_le_one.mp (show s.card ≤ 1 by simpa using small) j hj i hi
      exact eq.symm ▸ hx
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      refine alone.trans (Subgroup.map_mono ?_)
      exact fun _ _ _ hj => by simp at hj
  | succ q ih =>
    obtain ⟨a,ha,he⟩ := Finset.exists_subset_card_eq
      (show min (2^q) s.card ≤ s.card from min_le_right _ _)
    let b := s \ a
    have hb : b.card ≤ 2^q := by
      dsimp [b]
      rw [Finset.card_sdiff_of_subset ha,he]
      rw [Nat.pow_succ 2 q] at small
      omega
    have hab : ⁅simultaneous K a,simultaneous K b⁆ ≤ simultaneous K s := by
      apply Subgroup.commutator_le.mpr
      intro x hx y hy i hi
      by_cases h : i ∈ a
      · exact Subgroup.commutator_le_left (K i) ⊤
          (Subgroup.commutator_mem_commutator (hx i h) (Subgroup.mem_top _))
      · exact Subgroup.commutator_le_right ⊤ (K i)
          (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (hy i (Finset.mem_sdiff.mpr ⟨hi,h⟩)))
    rw [show t + 2*q.succ = t+2*q+2 by omega]
    refine (step _).trans ((Subgroup.commutator_mono (ih a (he.le.trans (min_le_left _ _)))
      (ih b hb)).trans ?_)
    rw [← Subgroup.map_commutator]
    exact Subgroup.map_mono hab

end Forest

#print axioms Forest.balanced
