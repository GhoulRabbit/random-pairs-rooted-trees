import WpLocalized

/-! A walk records only its designated letters. An occurrence is decorated
by the site occupied immediately before that step. -/
namespace Odometer.Frame
open WeakBranch
universe v
variable {I G Q : Type*} [Group G] [Group Q] {p : ℕ} {A : Frame.{v} G} {a : I → G}
variable [DecidableEq I] {n : ℕ} {x : A.X n} {s : Finset I}
attribute [local instance] Odometer.Frame.finite

def decorate (A : Frame G) (a : I → G) {n : ℕ} (x : A.X n) (s : Finset I) :
    List I → List (I × A.X n)
  | [] => []
  | i::w => if i ∈ s then (i,A.atPoint a x w) :: decorate A a x s w else decorate A a x s w

section
variable [DecidableEq (A.X n)]

theorem count_at (i : I) (z : A.X n) (t : List (I × A.X n)) (hi : i ∈ s) :
    (fun w => count p ((i,z)::t) (A.decorate a x s w)) =
      scan i (fun w => (if A.atPoint a x w = z then (1 : ZMod p) else 0) *
        count p t (A.decorate a x s w)) := by
  funext w
  induction w with
  | nil => simp [decorate, count, scan]
  | cons j w ih =>
    rw [decorate, scan]
    by_cases hj : j ∈ s
    · rw [ite_eq_left hj, count, scan, ← ih, count]
      by_cases h : i = j
      · subst j
        by_cases e : A.atPoint a x w = z
        · simp [e]
        · simp [e, Ne.symm e]
      · simp [h]
    · have hne : i ≠ j := fun e => hj (e ▸ hi)
      rw [ite_eq_right hj, ite_eq_right hne, zero_add, ih]

theorem count_absent (i : I) (z : A.X n) (t : List (I × A.X n)) (hi : i ∉ s) :
    (fun w => count p ((i,z)::t) (A.decorate a x s w)) = fun _ => 0 := by
  funext w
  induction w with
  | nil => simp [decorate, count, scan]
  | cons j w ih =>
    rw [decorate]
    by_cases hj : j ∈ s
    · have hne : i ≠ j := fun e => hi (e.symm ▸ hj)
      rw [ite_eq_left hj, count, scan]
      rw [count] at ih
      simp only [Prod.mk.injEq, hne, false_and, ite_false, zero_add, ih]
    · rw [ite_eq_right hj, ih]

theorem decorated_counts (h : ∀ i ∈ s, A.LocalScans a p i)
    (t : List (I × A.X n)) :
    A.Here a x (fun w => count p t (A.decorate a x s w)) := by
  induction t with
  | nil => exact .const 1
  | cons j t ih =>
    obtain ⟨i,z⟩ := j
    by_cases hi : i ∈ s
    · rw [count_at i z t hi]
      exact (ih.times fun u => if u = z then 1 else 0).scanned (h i hi)
    · rw [count_absent i z t hi]
      exact .const 0
end

def edge (A : Frame G) (a : I → G) (b : I → Q) {n : ℕ} (P : A.X n → Q)
    (r : I × A.X n) : Q :=
  (P (A.act n (a r.1) r.2))⁻¹ * b r.1 * P r.2

omit [DecidableEq I] in
theorem edge_identity {b : I → Q} {P : A.X n → Q}
    (fixed : ∀ j ∉ s, ∀ u, P (A.act n (a j) u) = b j * P u)
    (j : I) (hj : j ∉ s) (u : A.X n) : A.edge a b P (j,u) = 1 := by
  simp [edge, fixed j hj, mul_inv_rev]

theorem decorated_evaluation {b : I → Q} {P : A.X n → Q}
    (fixed : ∀ j ∉ s, ∀ u, P (A.act n (a j) u) = b j * P u) (x : A.X n) (w : List I) :
    ev b w = P (A.atPoint a x w) * ev (A.edge a b P) (A.decorate a x s w) * (P x)⁻¹ := by
  induction w with
  | nil => simp [ev, decorate]
  | cons i w ih =>
    rw [ev, ih, decorate, at_cons]
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi, ev]
      simp only [edge, mul_assoc, mul_inv_cancel_left]
    · rw [ite_eq_right hi, fixed i hi]
      simp only [mul_assoc]

variable [Fact p.Prime] [Finite Q]
theorem marked_walk (hp : IsPGroup p Q) (b : I → Q) (P : A.X n → Q)
    (h : ∀ i ∈ s, A.LocalScans a p i)
    (fixed : ∀ j ∉ s, ∀ u, P (A.act n (a j) u) = b j * P u) (x : A.X n) :
    ∃ m, ∀ u w, A.act m (ev a u) = A.act m (ev a w) → ev b u = ev b w := by
  classical
  let := Fintype.ofFinite (A.X n)
  let r := s ×ˢ (Finset.univ : Finset (A.X n))
  have hs : ∀ j ∉ r, A.edge a b P j = 1 := by
    rintro ⟨i,z⟩ hz
    exact edge_identity fixed i (fun hi => hz (Finset.mem_product.mpr ⟨hi,Finset.mem_univ z⟩)) z
  obtain ⟨t,ht⟩ := support_separation hp (A.edge a b P) hs
  choose k hk using fun w => (decorated_counts (x := x) h w).known.level
  refine ⟨max n (t.sup k), fun u w e => ?_⟩
  have he : ev (A.edge a b P) (A.decorate a x s u) = ev (A.edge a b P) (A.decorate a x s w) := by
    apply ht
    intro j hj
    exact (hk j).mono (le_trans (Finset.le_sup (f := k) hj) (le_max_right n _)) u w e
  have ee := A.refines (le_max_left n _) e
  rw [decorated_evaluation fixed x u, decorated_evaluation fixed x w, he]
  simp only [atPoint, ee]

end Odometer.Frame

#print axioms Odometer.Frame.count_at
#print axioms Odometer.Frame.count_absent
#print axioms Odometer.Frame.decorated_counts
#print axioms Odometer.Frame.edge_identity
#print axioms Odometer.Frame.decorated_evaluation
#print axioms Odometer.Frame.marked_walk
