import Mathlib

def wishpool_target_prop : Prop :=
  let avoiders (m a : ℕ) (p : Fin m → Fin a) (n k : ℕ) : Type :=
    {word : Fin n → Fin k //
      Function.Surjective word ∧
        ¬ (∃ positions : Fin m → Fin n,
          StrictMono positions ∧
            ∀ i j : Fin m, i < j →
              ((word (positions i) < word (positions j) ↔ p i < p j) ∧
               (word (positions i) = word (positions j) ↔ p i = p j)))}
  ∀ (m a b : ℕ) (p : Fin m → Fin a) (q : Fin m → Fin b),
    Function.Surjective p →
    Function.Surjective q →
    (∀ n k : ℕ, Nat.card (avoiders m a p n k) = Nat.card (avoiders m b q n k)) →
    ∀ n k : ℕ,
      ∃ e : avoiders m a p n k ≃ avoiders m b q n k,
        ∀ (word : avoiders m a p n k) (letter : Fin k),
          Nat.card {i : Fin n // word.val i = letter} =
            Nat.card {i : Fin n // (e word).val i = letter}
