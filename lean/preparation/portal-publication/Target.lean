import Mathlib

open Finset

variable {α : Type} [DecidableEq α]

inductive DubinPeled.Atomic (d : ℕ) : Finset α → Finset (Finset α) → Prop where
  | leaf (V : Finset α) (size : V.card = d + 1) : DubinPeled.Atomic d V {V}
  | split {U V : Finset α} {F H : Finset (Finset α)}
      (left : DubinPeled.Atomic d U F) (right : DubinPeled.Atomic d V H)
      (overlap : (U ∩ V).card = d) : DubinPeled.Atomic d (U ∪ V) (F ∪ H)


def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ a : ℝ, 0 < a → a < 1/2 →
    ∃ N : ℕ, ∀ k ≥ N, ∀ F : Finset (Finset (Fin k)), DubinPeled.Atomic d Finset.univ F →
      ∃ S : Finset (Fin k), ∃ H ⊆ F, DubinPeled.Atomic d S H ∧
        a*k ≤ S.card ∧ (S.card : ℝ) ≤ 2*a*k ∧ (F \ H).card = k - S.card ∧
        ((∀ v, 2 ≤ (F.filter (v ∈ ·)).card) →
          ∀ v ∉ S, 2 ≤ ((F \ H).filter (v ∈ ·)).card)