import Uniform
import Potential

/-! A maximum over possibly dependent returns. The family can be a
completely different one on each fiber of the exposed information.
-/
namespace Pair.Adaptive
open Pair.Laws

variable {U I G : Type*} [Fintype U] [Fintype I] [Fintype G]

theorem transport [Nonempty G] {f : U → G} (hf : balanced f) (w : G → ℝ) :
    (Fintype.card G : ℝ) * ∑ u, w (f u) = (Fintype.card U : ℝ) * ∑ g, w g := by
  classical
  let c (g : G) := (Finset.univ.filter fun u => f u = g).card
  obtain ⟨g⟩ := ‹Nonempty G›
  have uniform (y : G) : c y = c g := by
    have h := fibers hf y g
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
        Fintype.card_subtype,Fintype.card_subtype] at h
    exact h
  have key (v : G → ℝ) : ∑ u, v (f u) = (c g : ℝ) * ∑ y, v y := by
    rw [← Finset.sum_fiberwise Finset.univ f fun u => v (f u), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    have e : ∑ u ∈ Finset.univ.filter (fun u => f u = y), v (f u) =
        ∑ _u ∈ Finset.univ.filter (fun u => f u = y), v y :=
      Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2]
    rw [e,Finset.sum_const,nsmul_eq_mul,← uniform y]
  have size := key (fun _ => 1)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at size
  rw [key w,size]
  ring

theorem sum_square (R : U → ℝ) :
    (∑ u, R u)^2 ≤ (Fintype.card U : ℝ)*∑ u, (R u)^2 := by
  have row (x : U) : 2 * R x * ∑ u, R u ≤
      (Fintype.card U : ℝ)*(R x)^2 + ∑ u, (R u)^2 := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun u _ =>
      show 2 * R x * R u ≤ (R x)^2 + (R u)^2 by nlinarith [sq_nonneg (R x - R u)])
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at h
    exact h
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => row x)
  rw [← Finset.sum_mul,← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  linarith

theorem dependent_returns [Nonempty G] (f : I → U → G) (hf : ∀ i, balanced (f i))
    (w : G → ℝ) (R : U → ℝ) (B : ℝ)
    (input : (∑ g, (w g)^2) ≤ (Fintype.card G : ℝ)*B)
    (maximal : ∀ u, ∃ i, R u = w (f i u)) :
    (∑ u, R u)^2 ≤ (Fintype.card U : ℝ)^2 * (Fintype.card I : ℝ) * B := by
  classical
  have each (i : I) : (∑ u, (w (f i u))^2) ≤ (Fintype.card U : ℝ) * B := by
    have h := transport (hf i) (fun g => (w g)^2)
    have p : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
    apply le_of_mul_le_mul_left _ p
    linarith [mul_le_mul_of_nonneg_left input (show 0 ≤ (Fintype.card U : ℝ) by positivity)]
  have row (u : U) : (R u)^2 ≤ ∑ i, (w (f i u))^2 := by
    obtain ⟨i,hi⟩ := maximal u
    rw [hi]
    exact Finset.single_le_sum (f := fun j => (w (f j u))^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun u _ => row u)
  rw [Finset.sum_comm] at h
  have h' := h.trans (Finset.sum_le_sum fun i _ => each i)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h'
  exact (sum_square R).trans
    ((mul_le_mul_of_nonneg_left h' (show 0 ≤ (Fintype.card U : ℝ) by positivity)).trans_eq
      (by ring))

/-- An arbitrary choice of a family, based on the exposed information,
is allowed. There is no independence hypothesis between the I outputs. -/
theorem adaptive [Nonempty G] {A J : Type*} (choices : A → J)
    (f : A → J → I → U → G) (hf : ∀ x j i, balanced (f x j i))
    (w : G → ℝ) (R : A → U → ℝ) (B : ℝ)
    (input : (∑ g, (w g)^2) ≤ (Fintype.card G : ℝ)*B)
    (maximal : ∀ x u, ∃ i, R x u = w (f x (choices x) i u)) (x : A) :
    (∑ u, R x u)^2 ≤ (Fintype.card U : ℝ)^2 * (Fintype.card I : ℝ) * B :=
  dependent_returns _ (hf x (choices x)) w (R x) B input (maximal x)

#print axioms transport
#print axioms sum_square
#print axioms dependent_returns
#print axioms adaptive
end Pair.Adaptive
