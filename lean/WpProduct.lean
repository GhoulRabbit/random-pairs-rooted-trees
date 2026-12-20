import WpRowSpan
import WpDecorate
import WpColor

/-! Adjoining marked generators to a prescribed group, without imposing
any freeness hypothesis on the group itself. -/
namespace Odometer.Frame
open WeakBranch
universe u v t
variable {F G Q I : Type*} [Group F] [Group G] [Group Q]
variable [TopologicalSpace F] [CompactSpace F]
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
variable [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
variable {p : ℕ} [Fact p.Prime] {A : Frame.{v} G} {ι : F →* G} {y : I → G}
variable {Y : Type u} [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
variable [DecidableEq F] [DecidableEq I]

def SumsPresent (D : Portrait A p) (ι : F →* G) (y : I → G) : Prop :=
  ∀ i, D.IndependentRows (Sum.elim ι y) (.inr i)

attribute [local instance] Frame.finite

theorem span_product (D : Portrait A p) (B : Boundary A ι Y)
    (hi : Continuous ι) (hc : ∀ n, OpenFibres (A.act n))
    (hy : NullAtOne y) (hd : ∀ i, D.SpansLetter (Sum.elim ι y) (.inr i))
    (hq : ResidualP.{t} p Q) (b : F →* Q) (hb : Continuous b)
    (c : I → Q) (hc' : NullAtOne c) :
    ∃! f : generated (Sum.elim ι y) →* Q, Continuous f ∧
      (∀ g, f (generator (Sum.elim ι y) (.inl g)) = b g) ∧
      (∀ i, f (generator (Sum.elim ι y) (.inr i)) = c i) := by
  have h : Compatible.{t} p (Sum.elim ι y) (Sum.elim b c) := by
    intro P _ _ hp π hπ
    obtain ⟨n,hn⟩ := B.uniform (fun m g => (hc m (ι g)).preimage hi)
      (π.comp b) (fun g => (hπ (b g)).preimage hb)
    obtain ⟨C,hC⟩ := color ((A.act n).comp ι) (π.comp b) hn
    obtain ⟨s,hs⟩ := hy _ (hc n 1) rfl
    obtain ⟨r,hr⟩ := hc' _ (hπ 1) rfl
    let z : Finset (F ⊕ I) := (s ∪ r).image Sum.inr
    have hscan : ∀ i ∈ z, A.LocalScans (Sum.elim ι y) p i := by
      intro i hz
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
      exact D.span_scans (hd j)
    let d := π ∘ Sum.elim b c
    have hfix : ∀ j ∉ z, ∀ u, C (A.act n (Sum.elim ι y j) u) = d j * C u := by
      intro j hj u
      cases j with
      | inl g => exact hC g u
      | inr i =>
        have ns : i ∉ s ∪ r := fun e => hj (Finset.mem_image.mpr ⟨i, e, rfl⟩)
        have one : A.act n (y i) = A.act n 1 := hs i fun h => ns (Finset.mem_union_left _ h)
        have zero : π (c i) = π 1 := hr i fun h => ns (Finset.mem_union_right _ h)
        change C (A.act n (y i) u) = π (c i) * C u
        simp [one, zero]
    obtain ⟨m,hm⟩ := marked_walk hp d C hscan hfix (B.proj n (Classical.arbitrary Y))
    exact word_factor (Sum.elim ι y) d _ (hc m) hm
  obtain ⟨f,⟨hf,he⟩,hu⟩ := compatible_extension h hq
  refine ⟨f, ⟨hf,fun g => he (.inl g),fun i => he (.inr i)⟩, ?_⟩
  rintro g ⟨hg,hg₁,hg₂⟩
  refine hu g ⟨hg, ?_⟩
  exact Sum.rec hg₁ hg₂

theorem free_product (D : Portrait A p) (B : Boundary A ι Y)
    (hi : Continuous ι) (hc : ∀ n, OpenFibres (A.act n))
    (hy : NullAtOne y) (hd : SumsPresent D ι y)
    (hq : ResidualP.{t} p Q) (b : F →* Q) (hb : Continuous b)
    (c : I → Q) (hc' : NullAtOne c) :
    ∃! f : generated (Sum.elim ι y) →* Q, Continuous f ∧
      (∀ g, f (generator (Sum.elim ι y) (.inl g)) = b g) ∧
      (∀ i, f (generator (Sum.elim ι y) (.inr i)) = c i) := by
  exact span_product D B hi hc hy (fun i => D.span_of_pair (hd i)) hq b hb c hc'

end Odometer.Frame

#print axioms Odometer.Frame.span_product
#print axioms Odometer.Frame.free_product
