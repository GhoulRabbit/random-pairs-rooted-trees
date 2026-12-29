import WbWords
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Subgroup

/-! Passing from finite observations of positive words to continuous morphisms
on the closed subgroup they generate. -/
namespace WeakBranch
variable {I G Q P : Type*} [Group G] [Group Q] [Group P]

theorem ev_append (a : I → G) (u v : List I) :
    ev a (u ++ v) = ev a u * ev a v := by
  induction u with
  | nil => simp [ev]
  | cons i t ih => simp only [List.cons_append, ev, ih, mul_assoc]

theorem pow_word (a : I → G) (w : List I) (n : ℕ) :
    ∃ v, ev a v = ev a w ^ n := by
  induction n with
  | zero => exact ⟨[], by simp [ev]⟩
  | succ k ih =>
    obtain ⟨v, hv⟩ := ih
    exact ⟨v ++ w, by rw [ev_append, hv, pow_succ]⟩

theorem positive_image [Finite P] (a : I → G) (π : G →* P)
    {g : G} (hg : g ∈ Subgroup.closure (Set.range a)) :
    ∃ w, π (ev a w) = π g := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨[i], by simp [ev]⟩
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨v, hv⟩ := hx
    obtain ⟨w, hw⟩ := hy
    exact ⟨v ++ w, by rw [ev_append, map_mul, hv, hw, map_mul]⟩
  | inv x _ hx =>
    obtain ⟨w, hw⟩ := hx
    obtain ⟨v, hv⟩ := pow_word a w (orderOf (π x) - 1)
    refine ⟨v, ?_⟩
    rw [hv, map_pow, hw, map_inv, ← mul_eq_one_iff_eq_inv, ← pow_succ,
      Nat.sub_add_cancel (orderOf_pos _), pow_orderOf_eq_one]

variable [TopologicalSpace G] [IsTopologicalGroup G]

def generated (a : I → G) : Subgroup G := (Subgroup.closure (Set.range a)).topologicalClosure

theorem generated_closed (a : I → G) : IsClosed (generated a : Set G) :=
  Subgroup.isClosed_topologicalClosure _

theorem generated_minimal {a : I → G} (H : Subgroup G) (hc : IsClosed (H : Set G))
    (ha : ∀ i, a i ∈ H) : generated a ≤ H := by
  apply Subgroup.topologicalClosure_minimal _ _ hc
  rw [Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  exact ha i

def generator (a : I → G) (i : I) : generated a :=
  ⟨a i, (Subgroup.closure (Set.range a)).le_topologicalClosure
    (Subgroup.subset_closure (Set.mem_range_self i))⟩

def OpenFibres (π : G →* P) : Prop := ∀ g : G, IsOpen {h : G | π h = π g}

theorem positive_dense [Finite P] (a : I → G) (π : G →* P) (hπ : OpenFibres π)
    (g : generated a) : ∃ w, π (ev a w) = π g.val := by
  have hc : g.val ∈ closure (Subgroup.closure (Set.range a) : Set G) := g.property
  obtain ⟨h, he, hh⟩ := mem_closure_iff.mp hc _ (hπ g.val) rfl
  obtain ⟨w, hw⟩ := positive_image a π hh
  exact ⟨w, hw.trans he⟩

theorem word_factor [Finite P] (a : I → G) (b : I → Q) (π : G →* P)
    (hπ : OpenFibres π)
    (he : ∀ u v : List I, π (ev a u) = π (ev a v) → ev b u = ev b v) :
    ∃ f : generated a →* Q, OpenFibres f ∧ ∀ i, f (generator a i) = b i := by
  choose w hw using positive_dense a π hπ
  let f : generated a → Q := fun g => ev b (w g)
  have hf (g : generated a) (v : List I) (h : π (ev a v) = π g.val) :
      f g = ev b v := he _ _ ((hw g).trans h.symm)
  have h1 : f 1 = 1 := hf 1 [] rfl
  have hm (x y : generated a) : f (x * y) = f x * f y := by
    change f (x * y) = ev b (w x) * ev b (w y)
    rw [← ev_append]
    apply hf
    rw [ev_append, map_mul, hw, hw, ← map_mul]
    rfl
  let F : generated a →* Q := ⟨⟨f, h1⟩, hm⟩
  refine ⟨F, ?_, ?_⟩
  · intro g
    rw [isOpen_iff_forall_mem_open]
    intro h hh
    refine ⟨{t : generated a | π t.val = π h.val}, ?_,
      (hπ h.val).preimage continuous_subtypeVal, rfl⟩
    intro t ht
    exact (he (w t) (w h) ((hw _).trans (Eq.trans ht (hw _).symm))).trans hh
  · intro i
    have h := hf (generator a i) [i] (by simp [generator, ev])
    change f (generator a i) = b i
    simpa only [ev, mul_one] using h

omit [IsTopologicalGroup G] in
theorem OpenFibres.continuous [TopologicalSpace Q] {f : G →* Q} (h : OpenFibres f) :
    Continuous f := by
  rw [continuous_def]
  intro s _
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨_, ?_, h x, rfl⟩
  intro y hy
  change f y ∈ s
  exact (show f y = f x from hy).symm ▸ (show f x ∈ s from hx)

theorem generator_ext [TopologicalSpace Q] [T2Space Q] {a : I → G}
    {f g : generated a →* Q} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ i, f (generator a i) = g (generator a i)) : f = g := by
  let K := f.eqLocus g
  have hc : IsClosed (K : Set (generated a)) := isClosed_eq hf hg
  have hmap : IsClosed (K.map (generated a).subtype : Set G) :=
    (Topology.IsClosedEmbedding.subtypeVal (generated_closed a)).isClosedMap _ hc
  have hle : generated a ≤ K.map (generated a).subtype :=
    generated_minimal _ hmap fun i => ⟨generator a i, he i, rfl⟩
  apply MonoidHom.ext
  intro x
  obtain ⟨y, hy, hyx⟩ := hle x.property
  have e : y = x := Subtype.ext hyx
  exact e ▸ (show f y = g y from hy)


end WeakBranch

#print axioms WeakBranch.ev_append
#print axioms WeakBranch.pow_word
#print axioms WeakBranch.positive_image
#print axioms WeakBranch.generated_closed
#print axioms WeakBranch.generated_minimal
#print axioms WeakBranch.positive_dense
#print axioms WeakBranch.word_factor
#print axioms WeakBranch.OpenFibres.continuous
#print axioms WeakBranch.generator_ext
