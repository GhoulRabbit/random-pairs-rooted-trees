import Uniform
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.BigOperators

/-! A union bound for character obstructions, counting the full collection
of loop labels with a prescribed exponent vector. Characters are written
multiplicatively. Only the cover by nontrivial characters and their
surjectivity and number are inputs. -/
namespace Pair.Characters
open Pair.Laws

variable {U K I J G : Type*}

theorem surjective_law [Group U] [Group K] [Finite U] (f : U →* K)
    (h : Function.Surjective f) : balanced f := by
  classical
  let g := Function.surjInv h
  have eq (k : K) : f (g k) = k := Function.surjInv_eq h k
  intro e
  let d := fun x => (g (e (f x)) * (g (f x))⁻¹) * x
  have rule (x) : f (d x) = e (f x) := by simp [d,eq]
  have inj : Function.Injective d := by
    intro x y he
    have same : f x = f y := e.injective (by rw [← rule,← rule y,he])
    unfold d at he
    rw [same] at he
    exact mul_left_cancel he
  exact ⟨Equiv.ofBijective d ⟨inj,Finite.injective_iff_surjective.mp inj⟩,rule⟩

variable [Fintype U] [Fintype K] [Fintype I] [Fintype J] [Fintype G]

theorem fiber (f : U → K) (hf : balanced f) (k : K) [DecidableEq K] :
    (Finset.univ.filter fun u => f u = k).card * Fintype.card K = Fintype.card U := by
  classical
  have h (x : K) : Fintype.card {u // f u = x} = Fintype.card {u // f u = k} := by
    simpa only [Nat.card_eq_fintype_card] using fibers hf x k
  have c := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Fintype.card_sigma] at c
  have c' := (Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => h x)).symm.trans c
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_subtype,mul_comm] at c'
  exact c'

theorem cover (f : J → U → K) (hf : ∀ j, balanced (f j)) (v : J → K)
    (s : Finset U) (bad : ∀ u ∈ s, ∃ j, f j u = v j) :
    s.card * Fintype.card K ≤ Fintype.card J * Fintype.card U := by
  classical
  let t (j : J) := Finset.univ.filter (fun x => f j x = v j)
  have sub : s ⊆ Finset.univ.biUnion t := by
    intro u hu
    obtain ⟨j,hj⟩ := bad u hu
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  calc
    _ ≤ (∑ j, (t j).card) * Fintype.card K :=
        Nat.mul_le_mul_right _ ((Finset.card_le_card sub).trans Finset.card_biUnion_le)
    _ = ∑ _j : J, Fintype.card U := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => fiber (f j) (hf j) (v j)
    _ = _ := by simp

variable [Group K] [Group G] [DecidableEq I]

theorem marked {p a h : ℕ} (cp : Fintype.card K = p) (dim : Fintype.card I = a+1)
    (cnt : Fintype.card J ≤ p^(h+1)) (test : J → G →* K)
    (onto : ∀ j, Function.Surjective (test j)) (v : J → I → K)
    (s : Finset (I → G)) (obstruction : ∀ f ∈ s, ∃ j, ∀ i, test j (f i) = v j i) :
    s.card * p^a ≤ p^h * Fintype.card (I → G) := by
  let F (j : J) : (I → G) →* (I → K) :=
    { toFun := fun x i => test j (x i)
      map_one' := by funext i; exact map_one _
      map_mul' := by intro a b; funext i; exact map_mul _ _ _ }
  have law (j : J) : balanced (F j) := by
    apply surjective_law
    intro z
    exact ⟨fun i => Function.surjInv (onto j) (z i),
      funext fun i => Function.surjInv_eq (onto j) (z i)⟩
  have h' := cover (fun j => F j) law v s (by
    intro f h
    obtain ⟨j,e⟩ := obstruction f h
    exact ⟨j,funext e⟩)
  have u := h'.trans (Nat.mul_le_mul_right _ cnt)
  rw [Fintype.card_fun,cp,dim,pow_succ,pow_succ,← mul_assoc,mul_right_comm (p^h)] at u
  have hp : 0 < p := cp ▸ Fintype.card_pos
  exact Nat.le_of_mul_le_mul_right u hp

#print axioms surjective_law
#print axioms fiber
#print axioms cover
#print axioms marked
end Pair.Characters
