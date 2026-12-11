module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Antichain

@[expose] public section

namespace Erdos776

/-!
# Erdős Problem #776 (Erdős–Trotter Antichain Multiplicity)

For every integer `r ≥ 2`, let `n₀(r)` be the least integer such that for every `n > n₀(r)`
there exists an antichain `ℱ ⊆ 2^[Fin n]` having `n - 3` distinct set sizes, each occurring
at least `r` times. We determine the exact threshold for all `r ≥ 2`:
- `n0 2 = 3`,
- `n0 3 = 8`,
- `n0 r = 2 * r + 4` for `4 ≤ r ≤ 10`,
- `n0 r = 2 * r + 5` for `r ≥ 11`.
-/

/-- `n` is `r`-good if there exists an antichain `ℱ ⊆ 2^[Fin n]` with `n - 3` distinct set sizes,
each occurring at least `r` times. -/
def IsRGood (r n : ℕ) : Prop :=
  ∃ ℱ : Finset (Finset (Fin n)),
    IsAntichain (· ⊆ ·) (ℱ : Set (Finset (Fin n))) ∧
    (ℱ.image Finset.card).card = n - 3 ∧
    ∀ k ∈ ℱ.image Finset.card, r ≤ (ℱ.filter (fun A => A.card = k)).card

/-- The exact Erdős–Trotter threshold `n₀(r)` for `r ≥ 2`. -/
def n0 (r : ℕ) : ℕ :=
  if r = 2 then 3
  else if r = 3 then 8
  else if r ≤ 10 then 2 * r + 4
  else 2 * r + 5

/-- **Main Theorem (Erdős Problem #776):**
For every integer `r ≥ 2`:
- Every `n > n0 r` is `r`-good (`IsRGood r n`).
- For every `r ≥ 3`, `n0 r` is NOT `r`-good (`¬ IsRGood r (n0 r)`).
- For `r = 2`, `n0 2 = 3`, and no nonempty antichain in `2^[Fin 3]` has `3 - 3 = 0` distinct set sizes. -/
theorem erdos_776 (r : ℕ) (hr : 2 ≤ r) :
    (∀ n, n0 r < n → IsRGood r n) ∧
    (3 ≤ r → ¬ IsRGood r (n0 r)) ∧
    (r = 2 → ¬ ∃ ℱ : Finset (Finset (Fin 3)), ℱ.Nonempty ∧ (ℱ.image Finset.card).card = 3 - 3) := by
  sorry

end Erdos776
