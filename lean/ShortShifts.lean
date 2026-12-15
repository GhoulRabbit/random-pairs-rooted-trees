import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
A walk may traverse any ordinary edge or its reverse. Only the designated
permutation carries a weight, counted with sign, in units of the chosen power.
-/
namespace Pair.Shifts

variable {V : Type*} {R : V → V → Prop} {y : V → V}

inductive Walk (R : V → V → Prop) (y : V → V) (q : ℕ) : V → V → ℤ → Prop where
  | stay (u) : Walk R y q u u 0
  | plain {u v} : R u v → Walk R y q u v 0
  | jump (u) : Walk R y q u (y^[q] u) 1
  | rev {u v k} : Walk R y q u v k → Walk R y q v u (-k)
  | join {u v w k l} : Walk R y q u v k → Walk R y q v w l → Walk R y q u w (k + l)

theorem many (R : V → V → Prop) (y : V → V) (r t : ℕ) (u : V) :
    Walk R y r u (y^[r*t] u) (t : ℤ) := by
  rw [Function.iterate_mul]
  induction t with
  | zero => exact Walk.stay u
  | succ t ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ]
    exact ih.join (.jump _)

theorem refine_steps {q r d : ℕ} {u v : V} {k : ℤ}
    (w : Walk R y q u v k) (eq : q = r*d) :
    Walk R y r u v (k * (d : ℤ)) := by
  induction w with
  | stay u => rw [zero_mul]; exact .stay u
  | plain h => rw [zero_mul]; exact .plain h
  | jump u => rw [one_mul,eq]; exact many R y r d u
  | rev _ ih => rw [neg_mul]; exact ih.rev
  | join _ _ h g => rw [add_mul]; exact h.join g

theorem split_shift {p : ℕ} (hp : 1 < p) (m : ℕ) {d : ℕ}
    (hd : 0 < d) (lt : d < p^m) :
    ∃ l < m, ∃ t a : ℕ, d = p^l * t ∧ ¬ p ∣ t ∧ p^m = p^l * (p*a) := by
  induction m generalizing d with
  | zero => simp at lt; omega
  | succ m ih =>
    by_cases h : p ∣ d
    · obtain ⟨b,rfl⟩ := h
      rw [pow_succ'] at lt
      have lt' := (Nat.mul_lt_mul_left (by omega : 0 < p)).mp lt
      have hb : 0 < b := Nat.pos_of_ne_zero fun e => by simp [e] at hd
      obtain ⟨l,hl,t,a,e,hn,ep⟩ := ih hb lt'
      exact ⟨l+1, by omega,t,a,by rw [pow_succ',e,mul_assoc],hn,by
        rw [pow_succ' p m, pow_succ' p l, ep, mul_assoc]⟩
    · exact ⟨0, by omega,d,p^m,by simp,h,by rw [pow_zero,one_mul,pow_succ']⟩

/-- No smaller power has a loop with nonzero signed weight modulo p.
There need not be a marked loop at the present power in this component. -/
def clean (R : V → V → Prop) (y : V → V) (S : Set V) (p m : ℕ) :=
  ∀ l < m, ∀ u ∈ S, ∀ k : ℤ, Walk R y (p^l) u u k → (p : ℤ) ∣ k

theorem no_shortcut {S : Set V} {p m : ℕ} (hp : 1 < p)
    (minimal : clean R y S p m) {u v : V} (hu : u ∈ S) {k : ℤ}
    (path : Walk R y (p^m) u v k) {d : ℕ} (hd : 0 < d) (lt : d < p^m)
    (e : y^[d] u = v) : False := by
  obtain ⟨l,hl,t,a,eq,hn,ep⟩ := split_shift hp m hd lt
  have first := many R y (p^l) t u
  rw [← eq,e] at first
  have second := (refine_steps path ep).rev
  have d1 := minimal l hl u hu _ (first.join second)
  have d2 : (p : ℤ) ∣ -(k * ((p*a : ℕ) : ℤ)) := by
    refine ⟨-(k * (a : ℤ)), ?_⟩
    rw [Nat.cast_mul]
    ring
  have d3 : (p : ℤ) ∣ (t : ℤ) + -(k * ((p*a : ℕ) : ℤ)) - -(k * ((p*a : ℕ) : ℤ)) := by
    obtain ⟨a',ha'⟩ := d1
    obtain ⟨b',hb'⟩ := d2
    exact ⟨a' - b', by rw [ha',hb',mul_sub]⟩
  rw [add_sub_cancel_right] at d3
  exact hn (Int.ofNat_dvd.mp d3)

theorem disjoint {S : Set V} {p m : ℕ} (hp : 1 < p)
    (minimal : clean R y S p m) (inj : Function.Injective y)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) {k : ℤ} (path : Walk R y (p^m) u v k)
    {i j : ℕ} (hi : i < p^m) (hj : j < p^m) (e : y^[i] u = y^[j] v) :
    u = v ∧ i = j := by
  rcases lt_trichotomy i j with h|rfl|h
  · have eq : y^[j-i] v = u := by
      apply inj.iterate i
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le h.le,e]
    exact (no_shortcut hp minimal hv path.rev (Nat.sub_pos_of_lt h) (by omega) eq).elim
  · exact ⟨inj.iterate _ e, rfl⟩
  · have eq : y^[i-j] u = v := by
      apply inj.iterate j
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le h.le,e]
    exact (no_shortcut hp minimal hu path (Nat.sub_pos_of_lt h) (by omega) eq).elim

#print axioms many
#print axioms refine_steps
#print axioms split_shift
#print axioms no_shortcut
#print axioms disjoint
end Pair.Shifts
