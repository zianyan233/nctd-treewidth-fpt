module

public import Mathlib.Data.Finset.Card

@[expose] public section

namespace NCTD

universe u v

variable {C : Type u} {X : Type v}

def PosSep (E : C → X → Prop) (A : C → Finset X) (c d : C) : Prop :=
  ∃ x ∈ A c, ¬ E d x

def NegSep (E : C → X → Prop) (B : C → Finset X) (c d : C) : Prop :=
  ∃ x ∈ B c, E d x

def Separated (E : C → X → Prop) (A B : C → Finset X) : Prop :=
  ∀ c d, c ≠ d → PosSep E A c d ∨ PosSep E A d c ∨ NegSep E B c d ∨ NegSep E B d c

def Residual (E : C → X → Prop) (A B : C → Finset X) : Prop :=
  ∀ c d, c ≠ d → ¬ PosSep E A c d → ¬ PosSep E A d c →
    NegSep E B c d ∨ NegSep E B d c

/-- This eliminates precisely the pairs already separated by positive samples. -/
theorem separatedIffResidual (E : C → X → Prop) (A B : C → Finset X) :
    Separated E A B ↔ Residual E A B := by
  constructor
  · intro h c d hne hcd hdc
    rcases h c d hne with hp | hp | hn | hn
    · exact (hcd hp).elim
    · exact (hdc hp).elim
    · exact Or.inl hn
    · exact Or.inr hn
  · classical
    intro h c d hne
    by_cases hcd : PosSep E A c d
    · exact Or.inl hcd
    · by_cases hdc : PosSep E A d c
      · exact Or.inr (Or.inl hdc)
      · exact Or.inr (Or.inr (h c d hne hcd hdc))

def Negative (E : C → X → Prop) (B : C → Finset X) : Prop :=
  ∀ c x, x ∈ B c → ¬ E c x

def swapNeg [DecidableEq C] [DecidableEq X]
    (B : C → Finset X) (u : C) (old new : X) (c : C) : Finset X :=
  if c = u then insert new ((B c).erase old) else B c

private theorem negSepAfterSwap [DecidableEq C] [DecidableEq X]
    (E : C → X → Prop) (A B : C → Finset X) (u : C) (old new : X)
    (huse : ∀ v, u ≠ v → ¬ PosSep E A u v → ¬ PosSep E A v u →
      E v old → E v new)
    (c d : C) (hcd : c ≠ d) (hpos : ¬ PosSep E A c d)
    (hrev : ¬ PosSep E A d c) (hneg : NegSep E B c d) :
    NegSep E (swapNeg B u old new) c d := by
  obtain ⟨x, hx, hE⟩ := hneg
  by_cases hcu : c = u
  · subst c
    by_cases hxo : x = old
    · subst x
      refine ⟨new, ?_, huse d hcd hpos hrev hE⟩
      rw [swapNeg, if_pos rfl]
      exact Finset.mem_insert_self _ _
    · refine ⟨x, ?_, hE⟩
      rw [swapNeg, if_pos rfl]
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hxo, hx⟩))
  · refine ⟨x, ?_, hE⟩
    rw [swapNeg, if_neg hcu]
    exact hx

/-- The exact data needed by a separator representative: its replacement
    may coincide with an existing chosen example, preserves each residual
    directed witness, remains negative, and never increases any budget. -/
theorem canonicalReplacement [DecidableEq C] [DecidableEq X]
    (E : C → X → Prop) (A B : C → Finset X) (u : C) (old new : X)
    (hneg : Negative E B) (hsep : Separated E A B)
    (hold : old ∈ B u) (hnew : ¬ E u new)
    (huse : ∀ v, u ≠ v → ¬ PosSep E A u v → ¬ PosSep E A v u →
      E v old → E v new) :
    Negative E (swapNeg B u old new) ∧
    Separated E A (swapNeg B u old new) ∧
    ∀ c, (swapNeg B u old new c).card ≤ (B c).card := by
  refine ⟨?_, ?_, ?_⟩
  · intro c x hx
    by_cases hcu : c = u
    · subst c
      rw [swapNeg, if_pos rfl] at hx
      rcases Finset.mem_insert.mp hx with heq | hkeep
      · subst x
        exact hnew
      · exact hneg u x (Finset.mem_of_mem_erase hkeep)
    · rw [swapNeg, if_neg hcu] at hx
      exact hneg c x hx
  · apply (separatedIffResidual E A (swapNeg B u old new)).mpr
    intro c d hne hcd hdc
    have h := (separatedIffResidual E A B).mp hsep c d hne hcd hdc
    rcases h with h | h
    · exact Or.inl (negSepAfterSwap E A B u old new huse c d hne hcd hdc h)
    · exact Or.inr (negSepAfterSwap E A B u old new huse d c hne.symm hdc hcd h)
  · intro c
    by_cases hcu : c = u
    · subst c
      rw [swapNeg, if_pos rfl]
      calc
        (insert new ((B u).erase old)).card ≤ ((B u).erase old).card + 1 :=
          Finset.card_insert_le _ _
        _ = (B u).card := Finset.card_erase_add_one hold
    · calc
        (swapNeg B u old new c).card = (B c).card := by rw [swapNeg, if_neg hcu]
        _ ≤ (B c).card := Nat.le_refl _

end NCTD
