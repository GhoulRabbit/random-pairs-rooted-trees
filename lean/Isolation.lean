import Intersections
import Mathlib.Data.Fintype.Basic

/-! Isolation by reserving a final coordinate for the second entry of a bracket.
The groups G i may differ, and no finiteness condition on the groups is needed. -/
namespace Forest
open scoped commutatorElement
variable {I F : Type*} [Group F] {G : I → Type*} [∀ i, Group (G i)]

def derivedAt (A : Type*) [Group A] : Subgroup A :=
  ⁅(⊤ : Subgroup A), (⊤ : Subgroup A)⁆

def eraseAt (f : ∀ i, F →* G i) (s : Finset I) : Subgroup F :=
  simultaneous (fun j => (f j).ker) s

theorem mem_eraseAt (f : ∀ i, F →* G i) (s : Finset I) (a : F) :
    a ∈ eraseAt f s ↔ ∀ j ∈ s, f j a = 1 := Iff.rfl

theorem correct_errors (f : ∀ i, F →* G i) (n : ℕ)
    (prev : ∀ (i : I) (s : Finset I), i ∉ s → s.card ≤ n →
      derivedAt (G i) ≤ (derivedAt F ⊓ eraseAt f s).map (f i))
    (i : I) (s : Finset I) (hi : i ∉ s) (hs : s.card ≤ n)
    (a : F) (err : ∀ j ∈ s, f j a ∈ derivedAt (G j)) :
    ∃ b ∈ eraseAt f s, f i b = f i a ∧ a⁻¹*b ∈ derivedAt F := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨a, (mem_eraseAt _ _ _).mpr (by simp), rfl, by rw [inv_mul_cancel]; exact (derivedAt F).one_mem⟩
  | @insert j s hj ih =>
    rw [Finset.card_insert_of_notMem hj] at hs
    have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
    have hji : j ≠ i := by
      intro h
      subst j
      exact hi (Finset.mem_insert_self i s)
    obtain ⟨b,hb,he,hder⟩ := ih his (by omega)
      (fun k hk => err k (Finset.mem_insert_of_mem hk))
    have hbj : f j b ∈ derivedAt (G j) := by
      have ha := err j (Finset.mem_insert_self _ _)
      have hd : f j (a⁻¹*b) ∈ derivedAt (G j) := by
        have hmap : (derivedAt F).map (f j) ≤ derivedAt (G j) := by
          unfold derivedAt
          rw [Subgroup.map_commutator]
          exact Subgroup.commutator_mono le_top le_top
        exact hmap ⟨_,hder,rfl⟩
      have hh := (derivedAt (G j)).mul_mem ha hd
      rwa [← map_mul, mul_inv_cancel_left] at hh
    have hj' : j ∉ insert i s := by simp [hji,hj]
    have hc := prev j (insert i s) hj' (by rwa [Finset.card_insert_of_notMem his])
      ((derivedAt (G j)).inv_mem hbj)
    obtain ⟨c,hc,hcj⟩ := hc
    have hcc := (mem_eraseAt _ _ _).mp hc.2
    refine ⟨b*c, (mem_eraseAt _ _ _).mpr ?_, ?_, ?_⟩
    · intro k hk
      rw [map_mul]
      rcases Finset.mem_insert.mp hk with rfl | hk
      · simp [hcj]
      · rw [(mem_eraseAt _ _ _).mp hb k hk, hcc k (Finset.mem_insert_of_mem hk), mul_one]
    · rw [map_mul, hcc i (Finset.mem_insert_self _ _), mul_one, he]
    · rw [← mul_assoc]
      exact (derivedAt F).mul_mem hder hc.1

theorem isolate_derived (f : ∀ i, F →* G i) (surj : ∀ i, Function.Surjective (f i))
    (pair : ∀ i j, j ≠ i → ∀ y : G i, ∃ b, f i b = y ∧ f j b = 1)
    (sparse : ∀ i, ∃ j, j ≠ i ∧ ∀ x : G i, ∃ a, f i a = x ∧
      ∀ l, l ≠ i → l ≠ j → f l a ∈ derivedAt (G l))
    (n : ℕ) (i : I) (s : Finset I) (hi : i ∉ s) (hs : s.card ≤ n) :
    derivedAt (G i) ≤ (derivedAt F ⊓ eraseAt f s).map (f i) := by
  classical
  induction n generalizing i s with
  | zero =>
    have hz := Finset.card_eq_zero.mp (by omega : s.card = 0)
    subst s
    have h : eraseAt f ∅ = ⊤ := by
      ext a
      simp [mem_eraseAt]
    rw [h, inf_top_eq]
    unfold derivedAt
    rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective _ (surj i)]
  | succ n ih =>
    by_cases h : s.card ≤ n
    · exact ih i s hi h
    obtain ⟨j,hji,sp⟩ := sparse i
    obtain ⟨k,hk,hkj⟩ : ∃ k ∈ s, j ∈ s → k = j := by
      by_cases hjs : j ∈ s
      · exact ⟨j,hjs,fun _ => rfl⟩
      obtain ⟨k,hk⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
      exact ⟨k,hk,fun h' => (hjs h').elim⟩
    have hki : k ≠ i := by rintro rfl; exact hi hk
    have his : i ∉ s.erase k := fun e => hi (Finset.mem_of_mem_erase e)
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    obtain ⟨a,ha,ea⟩ := sp x
    obtain ⟨u,hu,hui,_⟩ := correct_errors f n ih i (s.erase k) his
      (by rw [Finset.card_erase_of_mem hk]; omega) a (by
        intro l hl
        obtain ⟨hlk,hls⟩ := Finset.mem_erase.mp hl
        exact ea l (by rintro rfl; exact hi hls) (by rintro rfl; exact hlk (hkj hls).symm))
    obtain ⟨v,hvi,hvk⟩ := pair i k hki y
    refine ⟨⁅u,v⁆, ⟨Subgroup.commutator_mem_commutator
        (Subgroup.mem_top _) (Subgroup.mem_top _), (mem_eraseAt _ _ _).mpr ?_⟩, ?_⟩
    · intro l hl
      by_cases e : l = k
      · subst l
        simp [commutatorElement_def,hvk]
      · have h1 := (mem_eraseAt _ _ _).mp hu l (Finset.mem_erase.mpr ⟨e,hl⟩)
        simp [commutatorElement_def,h1]
    · simp [commutatorElement_def,hui,ha,hvi]

theorem simultaneous_derived [Fintype I] (f : ∀ i, F →* G i) (surj : ∀ i, Function.Surjective (f i))
    (pair : ∀ i j, j ≠ i → ∀ y : G i, ∃ b, f i b = y ∧ f j b = 1)
    (sparse : ∀ i, ∃ j, j ≠ i ∧ ∀ x : G i, ∃ a, f i a = x ∧
      ∀ l, l ≠ i → l ≠ j → f l a ∈ derivedAt (G l))
    (x : ∀ i, G i) (hx : ∀ i, x i ∈ derivedAt (G i)) :
    ∃ a ∈ derivedAt F, ∀ i, f i a = x i := by
  classical
  have aux : ∀ s : Finset I, ∃ a ∈ derivedAt F, ∀ i, f i a = if i ∈ s then x i else 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1,(derivedAt F).one_mem,fun i => by simp⟩
    | @insert i s hi ih =>
      obtain ⟨b,hb,eb⟩ := ih
      let t := Finset.univ.erase i
      obtain ⟨a,ha,ea⟩ := isolate_derived f surj pair sparse t.card i t
        (by simp [t]) le_rfl (hx i)
      refine ⟨a*b, (derivedAt F).mul_mem ha.1 hb, ?_⟩
      intro j
      rw [map_mul, eb]
      by_cases e : j = i
      · subst j
        simp [hi,ea]
      · have hj := (mem_eraseAt _ _ _).mp ha.2 j (by simp [t,e])
        simp [e,hj]
  obtain ⟨a,ha,ea⟩ := aux Finset.univ
  exact ⟨a,ha,fun i => by simpa using ea i⟩

end Forest
#print axioms Forest.mem_eraseAt
#print axioms Forest.correct_errors
#print axioms Forest.isolate_derived
#print axioms Forest.simultaneous_derived
