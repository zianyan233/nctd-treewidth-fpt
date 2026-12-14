module

public import Mathlib.Data.Finset.Card

@[expose] public section

namespace NCTD

universe u v

variable {C : Type u} {X : Type v}

/-- Failure of a one-label deletion to preserve the fingerprint profile supplies
    a row which must miss exactly the deleted example within the fingerprint. -/
theorem omittedOfProfile [DecidableEq X] (E : C → X → Prop)
    (c d : C) (F : Finset X) (x : X)
    (hprofile : ∀ b, (∀ z ∈ F, E b z) → ∀ z, E c z → E b z)
    (hrest : ∀ z ∈ F.erase x, E d z)
    (hbad : ∃ z, E c z ∧ ¬ E d z) : ¬ E d x := by
  intro hx
  have hfull : ∀ z ∈ F, E d z := by
    intro z hz
    by_cases hzx : z = x
    · subst z
      exact hx
    · exact hrest z (Finset.mem_erase.mpr ⟨hzx, hz⟩)
  obtain ⟨z, hcz, hdz⟩ := hbad
  exact hdz (hprofile d hfull z hcz)

/-- The concept-side witnesses indexed by distinct fingerprint examples are distinct. -/
theorem crownWitnessInjOn (E : C → X → Prop)
    (F : Finset X) (w : X → C)
    (hdiag : ∀ i ∈ F, ¬ E (w i) i)
    (hcross : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → E (w i) j) :
    Set.InjOn w (↑F : Set X) := by
  intro i hi j hj hij
  change i ∈ F at hi
  change j ∈ F at hj
  apply Classical.byContradiction
  intro hne
  have h := hcross i hi j hj hne
  rw [hij] at h
  exact hdiag j hj h

/-- Both sides of the induced crown have exactly |F|-1 positive neighbors
    at each vertex. The graph sorts are concept and example, not the same
    graph vertex even when they carry equal external labels. -/
theorem crownBothDegrees [DecidableEq X] [DecidableEq C]
    (E : C → X → Prop) [∀ c x, Decidable (E c x)]
    (F : Finset X) (w : X → C)
    (hdiag : ∀ i ∈ F, ¬ E (w i) i)
    (hcross : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → E (w i) j) :
    (F.image w).card = F.card ∧
    (∀ c ∈ F.image w, (F.filter (E c)).card = F.card - 1) ∧
    (∀ i ∈ F, ((F.image w).filter (fun c => E c i)).card = F.card - 1) := by
  have hinj := crownWitnessInjOn E F w hdiag hcross
  refine ⟨Finset.card_image_of_injOn hinj, ?_, ?_⟩
  · intro c hc
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
    have hset : F.filter (E (w i)) = F.erase i := by
      ext j
      constructor
      · intro hj
        obtain ⟨hjF, hjE⟩ := Finset.mem_filter.mp hj
        refine Finset.mem_erase.mpr ⟨?_, hjF⟩
        intro hji
        subst j
        exact hdiag i hi hjE
      · intro hj
        obtain ⟨hji, hjF⟩ := Finset.mem_erase.mp hj
        exact Finset.mem_filter.mpr ⟨hjF, hcross i hi j hjF hji.symm⟩
    rw [hset, Finset.card_erase_of_mem hi]
  · intro j hj
    have hset : (F.image w).filter (fun c => E c j) = (F.erase j).image w := by
      ext c
      constructor
      · intro hc
        obtain ⟨hcI, hcE⟩ := Finset.mem_filter.mp hc
        obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hcI
        rw [← heq] at hcE
        have hne : i ≠ j := by
          intro hij
          subst i
          exact hdiag j hj hcE
        exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩, heq⟩
      · intro hc
        obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hc
        obtain ⟨hne, hiF⟩ := Finset.mem_erase.mp hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, hiF, heq⟩, ?_⟩
        rw [← heq]
        exact hcross i hiF j hj hne
    have herase : Set.InjOn w (↑(F.erase j) : Set X) := by
      intro a ha b hb hab
      change a ∈ F.erase j at ha
      change b ∈ F.erase j at hb
      exact hinj (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) hab
    rw [hset, Finset.card_image_of_injOn herase, Finset.card_erase_of_mem hj]

end NCTD
