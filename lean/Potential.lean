import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
The reciprocal potential at one fixed address. The sample space is finite.
The child sizes can be arbitrary on the exceptional fibers. In particular the
orbit carrying the address may split, or the least power may need to change.
-/
namespace Pair.Potential

theorem row {p a b : ℕ} (hp : 2 ≤ p) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ((p : ℝ)*a) * (1 / b) ≤ 1 +
      ((p : ℝ)-1) * (if b < p*a then 1 else 0 : ℝ) +
      (p : ℝ)*(a-1 : ℝ) * (if b < a then 1 else 0 : ℝ) := by
  have gb : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have bp : 0 < (b : ℝ) := by linarith
  have gp : (2 : ℝ) ≤ p := by exact_mod_cast hp
  rw [← mul_div_assoc,mul_one, div_le_iff₀ bp]
  by_cases h : b < a
  · have lt : b < p*a := by nlinarith
    rw [if_pos h,if_pos lt]
    linarith [mul_le_mul_of_nonneg_left gb (show (0 : ℝ) ≤ p*(a : ℝ) by positivity)]
  rw [if_neg h]
  by_cases e : b < p*a
  · rw [if_pos e]
    have h' : (a : ℝ) ≤ b := by exact_mod_cast le_of_not_gt h
    nlinarith
  · rw [if_neg e]
    have h' : (p : ℝ)*a ≤ b := by exact_mod_cast le_of_not_gt e
    linarith

theorem cost {p a N B E S : ℝ} (hp : 2 ≤ p) (ha : 1 ≤ a)
    (hn : 0 ≤ N) (hs : p*a*S ≤ N + (p-1)*B + p*(a-1)*E)
    {M : ℝ} (hm : p*a ≤ M) (hb : M*B ≤ N) (he : M*p*E ≤ (p-1)*N) :
    S ≤ N * ((2*p-1)/p^2) * (1/a) := by
  have pp : 0 < p := by linarith
  have ap : 0 < a := by linarith
  have mp : 0 < M := lt_of_lt_of_le (mul_pos pp ap) hm
  have sum : M*(p*a*S) ≤ M*N+a*(p-1)*N := by
    linarith [mul_le_mul_of_nonneg_left hs mp.le,
      mul_le_mul_of_nonneg_left hb (show 0 ≤ p-1 by linarith),
      mul_le_mul_of_nonneg_left he (show 0 ≤ a-1 by linarith)]
  have last : (p*a*S)*p ≤ (2*p-1)*N := by
    apply le_of_mul_le_mul_left _ mp
    linarith [mul_le_mul_of_nonneg_right sum pp.le,
      mul_le_mul_of_nonneg_right hm (show 0 ≤ (p-1)*N by
        exact mul_nonneg (by linarith) hn)]
  rw [← mul_div_assoc,mul_one,le_div_iff₀ ap, ← mul_div_assoc,le_div_iff₀ (pow_pos pp 2)]
  linarith

theorem conditional {T : Type*} (s : Finset T) (b : T → ℕ) {p a : ℕ}
    (hp : 2 ≤ p) (ha : 1 ≤ a) (hb : ∀ x ∈ s, 1 ≤ b x)
    (bad : p^a * (s.filter fun x => b x < p*a).card ≤ s.card)
    (worse : p^a * p * (s.filter fun x => b x < a).card ≤ (p-1)*s.card) :
    (∑ x ∈ s, (1 : ℝ) / b x) ≤ (s.card : ℝ) * ((2*(p : ℝ)-1)/p^2) * (1/a) := by
  have eq := Finset.sum_le_sum (s := s) (fun x hx => row hp ha (hb x hx))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul,
    mul_one] at eq
  apply cost (by exact_mod_cast hp) (by exact_mod_cast ha) (by positivity) eq
    (M := (p : ℝ)^a)
  · exact_mod_cast Nat.mul_le_pow (by omega : p ≠ 1) a
  · exact_mod_cast bad
  · have ew : ((p^a * p * (s.filter fun x => b x < a).card : ℕ) : ℝ) ≤
        (((p-1)*s.card : ℕ) : ℝ) := by exact_mod_cast worse
    push_cast [Nat.cast_sub (show 1 ≤ p by omega)] at ew
    exact ew

theorem sharp {p : ℝ} (hp : 2 ≤ p) : (2*p-1)/p^2 ≤ 3/4 := by
  rw [div_le_iff₀ (pow_pos (by linarith) 2)]
  nlinarith

theorem progress {T I : Type*} [Fintype I] [DecidableEq I] (s : Finset T)
    (top : T → I) (p : ℕ) (a : I → ℕ) (b : T → ℕ)
    (hp : 2 ≤ p) (ha : ∀ i, 1 ≤ a i) (hb : ∀ x ∈ s, 1 ≤ b x)
    (bad : ∀ i, let t := s.filter fun x => top x = i
      p^(a i) * (t.filter fun x => b x < p*(a i)).card ≤ t.card)
    (worse : ∀ i, let t := s.filter fun x => top x = i
      p^(a i) * p * (t.filter fun x => b x < a i).card ≤ (p-1)*t.card) :
    (∑ x ∈ s, (1 : ℝ) / b x) ≤ ((2*(p : ℝ)-1)/p^2) * ∑ x ∈ s, (1 : ℝ) / a (top x) := by
  rw [← Finset.sum_fiberwise s top fun x => (1 : ℝ) / b x,
      ← Finset.sum_fiberwise s top fun x => (1 : ℝ) / a (top x), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let t := s.filter fun x => top x = i
  have eq : ∑ x ∈ t, (1 : ℝ) / a (top x) = ∑ _x ∈ t, (1 : ℝ) / a i :=
    Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
  rw [eq,Finset.sum_const,nsmul_eq_mul]
  apply (conditional t b hp (ha i) (fun x hx => hb x (Finset.mem_filter.mp hx).1)
    (bad i) (worse i)).trans_eq
  ring

theorem many_columns (p h a : ℕ) (hp : 2 ≤ p) :
    a * p^h ≤ (h+1) * p^a ∨ a ≤ h := by
  by_cases e : a ≤ h
  · exact Or.inr e
  left
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge e)
  clear e
  have grow : r + 1 ≤ p^r := by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ]; nlinarith
  rw [pow_add]
  calc
    _ ≤ ((h+1) * p^r) * p^h := Nat.mul_le_mul_right _ (by nlinarith)
    _ = _ := by ring

theorem generation_loss (p h a : ℕ) (hp : 2 ≤ p) (ha : 1 ≤ a)
    (q : ℝ) (hq : q ≤ 1) (hu : q * (p : ℝ)^a ≤ (p : ℝ)^h) :
    q ≤ ((h : ℝ) + 1) * (1 / a) := by
  have ap : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
  rw [← mul_div_assoc, mul_one, le_div_iff₀ ap]
  rcases many_columns p h a hp with c|c
  · have pp : 0 < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have d : (a : ℝ) * p^h ≤ ((h : ℝ)+1) * p^a := by exact_mod_cast c
    apply le_of_mul_le_mul_right _ (pow_pos pp a)
    nlinarith [mul_le_mul_of_nonneg_left hu ap.le]
  · have d : (a : ℝ) ≤ h := by exact_mod_cast c
    nlinarith

#print axioms cost
#print axioms sharp
#print axioms row
#print axioms conditional
#print axioms progress
#print axioms many_columns
#print axioms generation_loss
end Pair.Potential
