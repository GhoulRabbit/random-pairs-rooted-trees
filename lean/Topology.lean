import Density
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Algebra.Group.GroupTopology

namespace Alternating
open Filter Topology
variable {p : ℕ}
local instance discreteLevel (p n : ℕ) : TopologicalSpace (Equiv.Perm (Word p n)) := ⊥
local instance discreteLevel' (p n : ℕ) : DiscreteTopology (Equiv.Perm (Word p n)) := ⟨rfl⟩
@[instance_reducible] def congruence (p : ℕ) : TopologicalSpace (W p) :=
  ⨅ n, TopologicalSpace.induced (level p n) inferInstance
attribute [local instance] congruence

local instance levelGroup (p n : ℕ) : IsTopologicalGroup (Equiv.Perm (Word p n)) where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

theorem level_continuous (p n : ℕ) : Continuous (level p n) :=
  continuous_iInf_dom (i:=n) continuous_induced_dom

theorem all_levels {Y : Type*} [TopologicalSpace Y] {f : Y → W p}
    (hf : ∀ n, Continuous (fun y => level p n (f y))) : Continuous f :=
  continuous_iInf_rng.mpr (fun n => continuous_induced_rng.mpr (hf n))

local instance groupTopology (p : ℕ) : IsTopologicalGroup (W p) where
  continuous_mul := by
    apply all_levels
    intro n
    simp only [map_mul]
    exact ((level_continuous p n).comp continuous_fst).mul
      ((level_continuous p n).comp continuous_snd)
  continuous_inv := by
    apply all_levels
    intro n
    simp only [map_inv]
    exact (level_continuous p n).inv

theorem map_top_closure (H : Subgroup (W p)) (n : ℕ) :
    imageAt n H.topologicalClosure = imageAt n H := by
  apply le_antisymm _ (Subgroup.map_mono H.le_topologicalClosure)
  apply Subgroup.map_le_iff_le_comap.mpr
  apply H.topologicalClosure_minimal
  · exact Subgroup.map_le_iff_le_comap.mp le_rfl
  · exact (isClosed_discrete (imageAt n H : Set _)).preimage (level_continuous p n)

def closedSpan {k : ℕ} (x : Fin k → W p) := (Subgroup.closure (Set.range x)).topologicalClosure

end Alternating

#print axioms Alternating.level_continuous
#print axioms Alternating.all_levels
#print axioms Alternating.map_top_closure
