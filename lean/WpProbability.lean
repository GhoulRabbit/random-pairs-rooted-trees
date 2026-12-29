import WpRepeat
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.CompleteLattice
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Filter
import Mathlib.MeasureTheory.Measure.Interval
import Mathlib.MeasureTheory.Measure.Module
import Mathlib.MeasureTheory.Measure.OuterMeasure
import Mathlib.MeasureTheory.Measure.Sum

/-! The almost sure universal property. The input is a law on rows.
For every pattern we assume a geometric bound on the probability of
missing that pattern in a finite set of rows. No independence between tests at different base
levels n is required. -/
namespace Odometer.Frame.Portrait
open WeakBranch Filter MeasureTheory
open scoped ENNReal
universe v u t
variable {Ω F G I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable [Group F] [Group G] {A : Frame.{v} G} {p : ℕ}
variable (D : Portrait A p) (y : Ω → I → G)

def row (n m : ℕ) (ω : Ω) (i : I) := D.total n m (y ω i)

def Trials (μ : Measure Ω) : Prop :=
  ∀ n (f : I → A.X n → ZMod p), ∃ q : ℝ≥0∞, q < 1 ∧
    ∀ s : Finset ℕ, μ {ω | ∀ m ∈ s, D.row y n m ω ≠ f} ≤ q ^ s.card

theorem hits (law : D.Trials y μ) (n : ℕ) (f : I → A.X n → ZMod p) (κ : ℕ ↪ ℕ) :
    ∀ᵐ ω ∂μ, ∃ m, D.row y n (κ m) ω = f := by
  obtain ⟨q,hq,hs⟩ := law n f
  rw [ae_iff]
  refine le_antisymm ?_ zero_le
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
  refine Eventually.of_forall fun k => ?_
  have b := hs ((Finset.range k).map κ)
  rw [Finset.card_map, Finset.card_range] at b
  refine le_trans (measure_mono ?_) b
  rintro ω hw m hm he
  obtain ⟨l,_,rfl⟩ := Finset.mem_map.mp hm
  exact hw ⟨l,he⟩

attribute [local instance] Frame.finite
variable [Finite I] [Finite J] [Fact p.Prime] [DecidableEq I] [DecidableEq F]
variable [TopologicalSpace F] [IsTopologicalGroup F] [TopologicalSpace G]
variable {ι : F →* G}

theorem supplies (law : D.Trials y μ) (hi : Continuous ι) (hc : ∀ n, OpenFibres (A.act n))
    (r : J → F) (hr : generated r = ⊤) :
    ∀ᵐ ω ∂μ, SumsPresent D ι (y ω) := by
  choose κ hκ using D.recur hi hc r hr
  have h : ∀ᵐ ω ∂μ, ∀ n (f : I → A.X n → ZMod p), ∃ m, D.row y n (κ n m) ω = f :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun f => D.hits y law n f (κ n)
  filter_upwards [h] with ω hw
  intro i n f
  obtain ⟨m,hm⟩ := hw n fun j x => if i = j then f x else 0
  obtain ⟨l,hl⟩ := hw n 0
  refine ⟨κ n m, κ n l, ?_⟩
  rintro (g|j) x
  · simp only [Sum.elim_inl, hκ n m l g, sub_self, reduceCtorEq, ite_false]
  · have b := congrFun (congrFun hm j) x
    have c := congrFun (congrFun hl j) x
    simp only [row, Pi.zero_apply] at b c
    simp [b,c]

variable [CompactSpace F] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
variable {Y : Type u} [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
variable {Q : Type*} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [CompactSpace Q] [T2Space Q]

theorem almost_sure_product (law : D.Trials y μ) (B : Boundary A ι Y)
    (hi : Continuous ι) (hc : ∀ n, OpenFibres (A.act n))
    (r : J → F) (hr : generated r = ⊤) (hq : ResidualP.{t} p Q) :
    ∀ᵐ ω ∂μ, ∀ (b : F →* Q), Continuous b → ∀ c : I → Q,
      ∃! f : generated (Sum.elim ι (y ω)) →* Q, Continuous f ∧
        (∀ g, f (generator (Sum.elim ι (y ω)) (.inl g)) = b g) ∧
        (∀ i, f (generator (Sum.elim ι (y ω)) (.inr i)) = c i) := by
  let := Fintype.ofFinite I
  filter_upwards [D.supplies y law hi hc r hr] with ω h
  intro b hb c
  exact free_product D B hi hc (fun _ _ _ => ⟨Finset.univ, fun i h => (h (Finset.mem_univ i)).elim⟩)
    h hq b hb c (fun _ _ _ => ⟨Finset.univ, fun i h => (h (Finset.mem_univ i)).elim⟩)

end Odometer.Frame.Portrait

#print axioms Odometer.Frame.Portrait.hits
#print axioms Odometer.Frame.Portrait.supplies
#print axioms Odometer.Frame.Portrait.almost_sure_product
