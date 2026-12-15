import Potential
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp

/-!
The two linear characters on the free loops. Two independent columns give
any prescribed pair of residues. Zero voltage is treated separately from
the nonzero proportional cases in the sharp one-step bound.
-/
namespace Pair.Lift

variable {K I : Type*} [Field K]

def independent (e f : I → K) := ∃ i j, e i * f j - e j * f i ≠ 0

theorem dependent {e f : I → K} (nz : ∃ i, e i ≠ 0) (h : ¬independent e f) :
    ∃ c : K, f = fun j => c * e j := by
  obtain ⟨i,hi⟩ := nz
  refine ⟨f i / e i, ?_⟩
  funext j
  have u : e i * f j - e j * f i = 0 := by
    by_contra ne
    exact h ⟨i,j,ne⟩
  rw [div_mul_eq_mul_div,eq_div_iff hi]
  rw [mul_comm _ (e i),mul_comm _ (e j)]
  exact sub_eq_zero.mp u

theorem prescribe {e f : I → K} (h : independent e f) (r s : K) :
    ∃ i j u v, u * e i + v * e j = r ∧ u * f i + v * f j = s := by
  obtain ⟨i,j,ne⟩ := h
  let d := e i * f j - e j * f i
  refine ⟨i,j,(r * f j - s * e j)/d,(s * e i - r * f i)/d,?_,?_⟩
  · unfold d
    field_simp
    ring
  · unfold d
    field_simp
    ring

omit [Field K] in
theorem bound_image {E : Type*} [DecidableEq E] (s : Finset E) (t : Finset K)
    (m : K → E) (cover : ∀ u ∈ s, ∃ c ∈ t, m c = u) : s.card ≤ t.card :=
  (Finset.card_le_card (show s ⊆ t.image m from fun u hu =>
    Finset.mem_image.mpr (cover u hu))).trans Finset.card_image_le

variable [Fintype K] [Fintype I] [DecidableEq I] [DecidableEq K]

theorem failure_counts (e : I → K) (nz : ∃ i, e i ≠ 0)
    {p a : ℕ} (hc : Fintype.card K = p)
    (b : (I → K) → ℕ)
    (grow : ∀ f, independent e f → p*a ≤ b f) (keep : a ≤ b 0) :
    (Finset.univ.filter fun f => b f < p*a).card ≤ p ∧
    (Finset.univ.filter fun f => b f < a).card ≤ p-1 := by
  have all : (Finset.univ : Finset K).card = p := by rw [Finset.card_univ,hc]
  have one : ((Finset.univ : Finset K).erase 0).card = p-1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),all]
  let m (c : K) : I → K := fun i => c * e i
  constructor
  · refine le_trans (bound_image _ Finset.univ m ?_) all.le
    intro f hf
    obtain ⟨c,hc'⟩ := dependent (f := f) nz
      (fun ne => not_le_of_gt (Finset.mem_filter.mp hf).2 (grow _ ne))
    exact ⟨c,Finset.mem_univ _, hc'.symm⟩
  · refine le_trans (bound_image _ (Finset.univ.erase 0) m ?_) one.le
    intro f hf
    have pos : 1 ≤ p := hc ▸ Fintype.card_pos
    have he : b f < a := (Finset.mem_filter.mp hf).2
    have ng : ¬ independent e f := fun ne =>
      not_le_of_gt he ((Nat.le_mul_of_pos_left a pos).trans (grow _ ne))
    obtain ⟨c,hc'⟩ := dependent nz ng
    have n : c ≠ 0 := by
      intro eq
      have f0 : f = 0 := by rw [hc',eq]; funext i; simp
      exact not_le_of_gt he (f0.symm ▸ keep)
    exact ⟨c,Finset.mem_erase.mpr ⟨n,Finset.mem_univ _⟩,hc'.symm⟩

theorem sharp_lift (e : I → K) (nz : ∃ i, e i ≠ 0)
    {p a : ℕ} (hc : Fintype.card K = p) (dim : Fintype.card I = a+1)
    (hp : 2 ≤ p) (ha : 1 ≤ a)
    (b : (I → K) → ℕ) (pos : ∀ f, 1 ≤ b f)
    (grow : ∀ f, independent e f → p*a ≤ b f) (keep : a ≤ b 0) :
    (∑ f, (1 : ℝ) / b f) ≤ (Fintype.card (I → K) : ℝ) * ((2*(p : ℝ)-1)/p^2) * (1/a) := by
  have ⟨bad,worse⟩ := failure_counts e nz hc b grow keep
  have total : (Finset.univ : Finset (I → K)).card = p^a*p := by
    rw [Finset.card_univ,Fintype.card_fun,dim,hc,pow_succ]
  rw [← Finset.card_univ]
  apply Potential.conditional _ b hp ha (fun f _ => pos f)
  · rw [total]
    exact Nat.mul_le_mul_left _ bad
  · rw [total,mul_comm (p-1)]
    exact Nat.mul_le_mul_left _ worse

#print axioms dependent
#print axioms prescribe
#print axioms bound_image
#print axioms failure_counts
#print axioms sharp_lift
end Pair.Lift
