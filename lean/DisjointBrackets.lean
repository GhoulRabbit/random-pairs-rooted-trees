import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group

/-! Moving a subtree once, and moving it to two distinct places. -/
namespace Forest
open scoped commutatorElement

variable {G : Type*} [Group G]

theorem isolate_left (x y u : G) (h : Commute u y) :
    ⁅x * u,y⁆ = ⁅x,y⁆ := by
  simp only [commutatorElement_def,mul_inv_rev]
  rw [mul_assoc x u y,h.eq]
  group

theorem isolate_right (x y v : G) (h : Commute v x) :
    ⁅x,y * v⁆ = ⁅x,y⁆ := by
  simp only [commutatorElement_def,mul_inv_rev]
  rw [← mul_assoc x y v, mul_assoc (x*y) v x⁻¹, h.inv_right.eq]
  group

theorem moved (x g : G) : ⁅x,g⁆ = x * (g * x * g⁻¹)⁻¹ := by
  simp only [commutatorElement_def]
  group

theorem forced_derived (N A : Subgroup G) [N.Normal] {g : G} (hg : g ∈ N)
    (h : ∀ x ∈ A, ∀ y ∈ A, Commute (g*x*g⁻¹) y) : ⁅A,A⁆ ≤ N := by
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  have hxg : ⁅x,g⁆ ∈ N := Subgroup.commutator_le_right ⊤ N
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) hg)
  have hg' : ⁅⁅x,g⁆,y⁆ ∈ N := Subgroup.commutator_le_left N ⊤
    (Subgroup.commutator_mem_commutator hxg (Subgroup.mem_top _))
  rwa [moved x, isolate_left _ _ _ (h x hx y hy).inv_left] at hg'

theorem two_moves (x y g t : G)
    (h : Commute (g*x*g⁻¹) y) (h' : Commute (t*y*t⁻¹) x)
    (h'' : Commute (g*x*g⁻¹) (t*y*t⁻¹)) :
    ⁅⁅x,g⁆,⁅y,t⁆⁆ = ⁅x,y⁆ := by
  rw [moved x,moved y,isolate_left _ _ _ (h.mul_right h''.inv_right).inv_left,
    isolate_right _ _ _ h'.inv_left]

theorem two_places (A K : Subgroup G) (hk : A ≤ K) {g t : G} (hg : g ∈ K) (ht : t ∈ K)
    (h : ∀ x ∈ A, ∀ y ∈ A, Commute (g*x*g⁻¹) y)
    (h' : ∀ y ∈ A, ∀ x ∈ A, Commute (t*y*t⁻¹) x)
    (h'' : ∀ x ∈ A, ∀ y ∈ A, Commute (g*x*g⁻¹) (t*y*t⁻¹)) :
    ⁅A,A⁆ ≤ ⁅⁅K,K⁆,⁅K,K⁆⁆ := by
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  rw [← two_moves x y g t (h x hx y hy) (h' y hy x hx) (h'' x hx y hy)]
  exact Subgroup.commutator_mem_commutator
    (Subgroup.commutator_mem_commutator (hk hx) hg)
    (Subgroup.commutator_mem_commutator (hk hy) ht)

end Forest

#print axioms Forest.isolate_left
#print axioms Forest.isolate_right
#print axioms Forest.moved
#print axioms Forest.forced_derived
#print axioms Forest.two_moves
#print axioms Forest.two_places
