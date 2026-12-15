import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
The rank variable r is the number of generators minus one.
The conclusion is uniform over r; the hypotheses are the finite-level
recursion, the elementary character bound and the trivial level-zero case.
-/
namespace Pair.Rank

theorem small_chance {p r : ℕ} (hp : 2 ≤ p) (hr : 1 ≤ r) :
    0 ≤ 1 / (p : ℝ)^(r+1) ∧ 1 / (p : ℝ)^(r+1) ≤ 1 / 4 := by
  have a : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have b : (4 : ℝ) ≤ (p : ℝ)^(r+1) := calc
    _ = 2^(1+1 : ℕ) := by norm_num
    _ ≤ (p : ℝ)^2 := pow_le_pow_left₀ (by norm_num) a 2
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  exact ⟨one_div_nonneg.mpr (by linarith), one_div_le_one_div_of_le (by norm_num) b⟩

theorem contraction {s x y p B : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/4)
    (hp : 2 ≤ p) (hb : 0 ≤ B) (hx : x ≤ B) (hy : p*y ≤ B) :
    s*x + (1-s)*y ≤ (5/8)*B := by
  have h : y ≤ B/2 := by
    by_cases h : 0 ≤ y
    · nlinarith
    · linarith
  have q := mul_le_mul_of_nonneg_left hx hs
  have r := mul_le_mul_of_nonneg_left h (show 0 ≤ 1-s by linarith)
  linarith [mul_le_mul_of_nonneg_right hs' hb]

theorem high_rank {p n r : ℕ} {b d : ℝ} (hp : 2 ≤ p) (hn : 1 ≤ n)
    (hr : 2*n ≤ r) (hb : 3/4 ≤ b) (hd : d*(p : ℝ)^r ≤ (p : ℝ)^n) :
    (r : ℝ)*d ≤ 2*(n : ℝ)*b^n := by
  have q : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have pp : 0 < (p : ℝ) := by linarith
  have bp : 0 ≤ b := by linarith
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hr
  have geom : (t : ℝ)+1 ≤ (p : ℝ)^t := by
    have h : (1 : ℝ) + (t : ℝ)*1 ≤ (1+1 : ℝ)^t := one_add_mul_le_pow (by norm_num) t
    have h' : (1+1 : ℝ)^t ≤ (p : ℝ)^t := pow_le_pow_left₀ (by norm_num) (by linarith) t
    linarith
  have lower : 1 ≤ (b * (p : ℝ))^n := one_le_pow₀ (by nlinarith)
  have ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ratio : ((2*n+t : ℕ) : ℝ) ≤ 2*(n : ℝ)*(p : ℝ)^t := by
    push_cast
    nlinarith
  apply le_of_mul_le_mul_right _ (pow_pos pp (2*n+t))
  calc
    _ ≤ ((2*n+t : ℕ) : ℝ) * (p : ℝ)^n := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ 2*(n : ℝ)*(p : ℝ)^t * (p : ℝ)^n :=
      mul_le_mul_of_nonneg_right ratio (by positivity)
    _ ≤ 2*(n : ℝ)*(p : ℝ)^t * (p : ℝ)^n * (b*(p : ℝ))^n :=
      le_mul_of_one_le_right (by positivity) lower
    _ = _ := by rw [pow_add, mul_pow, two_mul n, pow_add]; ring

theorem envelope {p : ℕ} {A b : ℝ} (D : ℕ → ℕ → ℝ)
    (hp : 2 ≤ p) (ha : 1 ≤ A) (hb : 3/4 ≤ b)
    (initial : ∀ r, 1 ≤ r → D 0 r = 0)
    (character : ∀ n r, 1 ≤ r → D n r * (p : ℝ)^r ≤ (p : ℝ)^n)
    (step : ∀ n r, 1 ≤ r → let s := 1 / (p : ℝ)^(r+1)
      D (n+1) r ≤ s * D n r + (1-s) * D n (p*r) + A*b^(n+1))
    (n r : ℕ) (hr : 1 ≤ r) :
    (r : ℝ)*D n r ≤ 12*A*(n : ℝ)*b^n := by
  have hA : 0 ≤ A := by linarith
  have hB : 0 ≤ b := by linarith
  have q : (2 : ℝ) ≤ p := by exact_mod_cast hp
  induction n generalizing r with
  | zero => simp [initial r hr]
  | succ n ih =>
    by_cases large : 2*(n+1) ≤ r
    · apply (high_rank hp (by omega) large hb (character (n+1) r hr)).trans
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ 12*A by linarith) (by positivity))
        (by positivity)
    let s : ℝ := 1 / (p : ℝ)^(r+1)
    have hs := small_chance hp hr
    have hx := ih r hr
    have hy : (p : ℝ) * ((r : ℝ) * D n (p*r)) ≤ 12*A*(n : ℝ)*b^n := by
      rw [← mul_assoc,← Nat.cast_mul]
      exact ih (p*r) (by nlinarith)
    have mixed := contraction hs.1 hs.2 q (by positivity) hx hy
    have err : (r : ℝ) ≤ 2*((n : ℝ)+1) := by exact_mod_cast (le_of_not_ge large)
    have slack : 0 ≤ 10*b - 15/2 := by linarith
    have bound := mul_le_mul_of_nonneg_right err (show 0 ≤ A*b^(n+1) by positivity)
    calc
      _ ≤ (r : ℝ) * (s * D n r + (1-s) * D n (p*r) + A*b^(n+1)) :=
        mul_le_mul_of_nonneg_left (step n r hr) (by positivity)
      _ ≤ (5/8)*(12*A*(n : ℝ)*b^n) + 2*((n : ℝ)+1)*(A*b^(n+1)) := by
        change s * _ + (1-s)*_ ≤ _ at mixed
        linarith
      _ ≤ _ := by
        rw [Nat.cast_succ,pow_succ]
        have t := mul_nonneg slack (show 0 ≤ A*(n : ℝ)*b^n by positivity)
        linarith [show 0 ≤ A*b^n*b by positivity]

#print axioms small_chance
#print axioms contraction
#print axioms high_rank
#print axioms envelope
end Pair.Rank
