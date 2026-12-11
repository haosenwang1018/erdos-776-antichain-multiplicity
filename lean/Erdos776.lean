module

public import Erdos776.Cascade
public import Erdos776.DGH
public import Erdos776.ShadowIdentities
public import Erdos776.ExplicitAntichain
public import Erdos776.LowerBound
public import Erdos776.UpperBound

@[expose] public section

attribute [-instance] instDecidableEqFin

open Finset Nat
open scoped FinsetFamily

namespace Erdos776

/-! # Complete Formalization of Erdős Problem #776 (Erdős–Trotter Antichain Multiplicity)

For every integer `r ≥ 2`, define the exact threshold `n0 r`:
- `n0 2 = 3`,
- `n0 3 = 8`,
- `n0 r = 2 * r + 4` for `4 ≤ r ≤ 10`,
- `n0 r = 2 * r + 5` for `r ≥ 11`.

We prove:
1. For every `r ≥ 2` and every `n > n0 r`, `IsRGood r n` holds (there exists an antichain
   `ℱ ⊆ 2^[Fin n]` with `n - 3` distinct set sizes, each occurring at least `r` times).
2. For every `r ≥ 3`, `¬ IsRGood r (n0 r)` (and for `r = 2`, no nonempty antichain in `2^[Fin 3]`
   has `3 - 3 = 0` distinct set sizes).
-/

/-- The exact Erdős–Trotter threshold `n₀(r)` for `r ≥ 2`. -/
def n0 (r : ℕ) : ℕ :=
  if r = 2 then 3
  else if r = 3 then 8
  else if r ≤ 10 then 2 * r + 4
  else 2 * r + 5

/-- Matching `shadowRec n` on `Icc 2 (n - 2)` with `iterShadow r (n - 2)`. -/
private lemma shadowRec_Icc2_eq (r n : ℕ) (hn : 4 ≤ n) :
    let f : ℕ → ℕ := fun k => if 2 ≤ k ∧ k ≤ n - 2 then r else 0
    ∀ d, d ≤ n - 4 → shadowRec n f (n - 2 - d) = iterShadow r (n - 2) d := by
  intro f
  have hzero : ∀ s, s ≤ 1 → shadowRec n f (n - s) = 0 := by
    intro s
    induction s with
    | zero => intro _; rw [Nat.sub_zero, shadowRec_top]; simp [f]; omega
    | succ s ihs =>
      intro hs
      rw [shadowRec_step n f (by omega), show n - (s + 1) + 1 = n - s by omega,
          ihs (by omega), lowerShadow_zero_left]
      simp [f]; omega
  intro d
  induction d with
  | zero =>
    intro _
    rw [Nat.sub_zero, shadowRec_step n f (by omega)]
    have h1 := hzero 1 le_rfl
    rw [show n - 1 = n - 2 + 1 by omega] at h1
    rw [h1, lowerShadow_zero_left]
    simp [f, iterShadow]; omega
  | succ d ih =>
    intro hd
    rw [shadowRec_step n f (by omega), show n - 2 - (d + 1) + 1 = n - 2 - d by omega, ih (by omega)]
    have hfk : f (n - 2 - (d + 1)) = r := by dsimp only [f]; rw [if_pos (by omega)]
    rw [hfk]
    rfl

/-- Sufficient DGH condition for `IsRGood r n` using `Icc 2 (n - 2)`. -/
private lemma isRGood_of_iterShadow_le (r n : ℕ) (hr : 1 ≤ r) (hn : 4 ≤ n)
    (h : iterShadow r (n - 2) (n - 4) ≤ n.choose 2) : IsRGood r n := by
  let f : ℕ → ℕ := fun k => if 2 ≤ k ∧ k ≤ n - 2 then r else 0
  have hmatch := shadowRec_Icc2_eq r n hn
  have h2_eq : shadowRec n f 2 = iterShadow r (n - 2) (n - 4) := by
    have := hmatch (n - 4) le_rfl
    rwa [show n - 2 - (n - 4) = 2 by omega] at this
  have hbound : ∀ k ≤ n, shadowRec n f k ≤ n.choose k := by
    have hge2 : ∀ k, 2 ≤ k → k ≤ n → shadowRec n f k ≤ n.choose k := by
      intro k hk1 hk2
      rcases le_or_gt k (n - 2) with hle | hgt
      · suffices ¬ n.choose k < shadowRec n f k by omega
        intro hgt_k
        have hprop : ∀ s, s ≤ k - 2 → n.choose (k - s) < shadowRec n f (k - s) := by
          intro s
          induction s with
          | zero => intro _; simpa using hgt_k
          | succ s ihs =>
            intro hs
            have hprev := ihs (by omega)
            rw [shadowRec_step n f (by omega), show k - (s + 1) + 1 = k - s by omega]
            have hmono := lowerShadow_mono (k - s) (Nat.le_of_lt hprev)
            rw [lowerShadow_choose (by omega) (by omega), show k - s - 1 = k - (s + 1) by omega] at hmono
            have hfk : f (k - (s + 1)) = r := by dsimp only [f]; rw [if_pos (by omega)]
            rw [hfk]; omega
        have hfin := hprop (k - 2) le_rfl
        rw [Nat.sub_sub_self hk1] at hfin
        omega
      · have hzero : ∀ s, s ≤ 1 → shadowRec n f (n - s) = 0 := by
          intro s
          induction s with
          | zero => intro _; rw [Nat.sub_zero, shadowRec_top]; simp [f]; omega
          | succ s ihs =>
            intro hs
            rw [shadowRec_step n f (by omega), show n - (s + 1) + 1 = n - s by omega,
                ihs (by omega), lowerShadow_zero_left]
            simp [f]; omega
        have h1 := hzero (n - k) (by omega)
        rw [Nat.sub_sub_self hk2] at h1
        omega
    intro k hk
    rcases le_or_gt 2 k with h2 | hlt2
    · exact hge2 k h2 hk
    · have hdown0 : ∀ s, s ≤ 2 → shadowRec n f (2 - s) ≤ n.choose (2 - s) := by
        intro s
        induction s with
        | zero => intro _; exact hge2 2 le_rfl (by omega)
        | succ s ihs =>
          intro hs
          have hprev := ihs (by omega)
          rw [shadowRec_step n f (by omega), show 2 - (s + 1) + 1 = 2 - s by omega]
          have hfk : f (2 - (s + 1)) = 0 := by dsimp only [f]; rw [if_neg (by omega)]
          rw [hfk, add_zero]
          have hmono := lowerShadow_mono (2 - s) hprev
          rw [lowerShadow_choose (by omega) (by omega), show 2 - s - 1 = 2 - (s + 1) by omega] at hmono
          exact hmono
      have := hdown0 (2 - k) (by omega)
      rwa [Nat.sub_sub_self (by omega)] at this
  obtain ⟨ℱ, hanti, hprof⟩ := dgh_sufficient hbound
  have himg : ℱ.image Finset.card = Icc 2 (n - 2) := by
    ext k
    simp only [mem_image, mem_Icc]
    constructor
    · rintro ⟨A, hA, rfl⟩
      by_contra hnot
      have hfk0 : f A.card = 0 := by dsimp only [f]; rw [if_neg hnot]
      have hcard_le : A.card ≤ n := by simpa using card_le_univ A
      have hEq := hprof A.card hcard_le
      rw [hfk0] at hEq
      have hpos : 0 < (ℱ.filter (fun B => B.card = A.card)).card :=
        Finset.card_pos.mpr ⟨A, mem_filter.mpr ⟨hA, rfl⟩⟩
      omega
    · intro hk
      have hEq := hprof k (by omega)
      have hfk : f k = r := by dsimp only [f]; rw [if_pos hk]
      rw [hfk] at hEq
      have hpos : 0 < (ℱ.filter (fun B => B.card = k)).card := by omega
      obtain ⟨A, hA⟩ := Finset.card_pos.mp hpos
      exact ⟨A, (mem_filter.mp hA).1, (mem_filter.mp hA).2⟩
  refine ⟨ℱ, hanti, ?_, ?_⟩
  · rw [himg, Nat.card_Icc]; omega
  · intro k hk
    rw [himg, mem_Icc] at hk
    have hEq := hprof k (by omega)
    dsimp only [f] at hEq
    rw [if_pos hk] at hEq
    omega

/-- Necessary DGH condition for `¬ IsRGood r n` when `3 ≤ r` and `5 ≤ n`. -/
private lemma not_isRGood_of_iterShadow_gt (r n : ℕ) (hr : 3 ≤ r) (hn : 5 ≤ n)
    (h : n.choose 2 < iterShadow r (n - 2) (n - 4)) : ¬ IsRGood r n := by
  intro ⟨ℱ, hanti, hsz, hmult⟩
  have hlevels : ℱ.image Finset.card = Icc 2 (n - 2) := level_reduction hr hn hanti hsz hmult
  let f : ℕ → ℕ := fun k => if 2 ≤ k ∧ k ≤ n - 2 then r else 0
  have hprof : ∀ k ≤ n, f k ≤ (ℱ.filter (fun A => A.card = k)).card := by
    intro k _
    unfold f
    split_ifs with hk
    · exact hmult k (hlevels ▸ mem_Icc.mpr hk)
    · exact Nat.zero_le _
  have hbound := dgh_necessary hanti hprof 2 (by omega)
  have h2_eq : shadowRec n f 2 = iterShadow r (n - 2) (n - 4) := by
    have := shadowRec_Icc2_eq r n (by omega) (n - 4) le_rfl
    rwa [show n - 2 - (n - 4) = 2 by omega] at this
  omega

/-- Finite positive cases: `r = 2` and `4 ≤ n ≤ 8`. -/
private lemma good_r2_small (n : ℕ) (hn1 : 4 ≤ n) (hn2 : n ≤ 8) : IsRGood 2 n := by
  interval_cases n
  all_goals
    apply isRGood_of_iterShadow_le 2 _ (by omega) (by omega)
    rw [← iterShadowFast_eq (B := 15) (by decide)]
    decide

/-- Finite positive cases: `r = 3` and `9 ≤ n ≤ 13`. -/
private lemma good_r3_small (n : ℕ) (hn1 : 9 ≤ n) (hn2 : n ≤ 13) : IsRGood 3 n := by
  interval_cases n
  all_goals
    apply isRGood_of_iterShadow_le 3 _ (by omega) (by omega)
    rw [← iterShadowFast_eq (B := 20) (by decide)]
    decide

/-- Finite positive cases: `4 ≤ r ≤ 10` and `n = 2 * r + 5`. -/
private lemma good_4_to_10_exact (r : ℕ) (hr1 : 4 ≤ r) (hr2 : r ≤ 10) : IsRGood r (2 * r + 5) := by
  interval_cases r
  all_goals
    apply isRGood_of_iterShadow_le _ _ (by omega) (by omega)
    rw [← iterShadowFast_eq (B := 30) (by decide)]
    decide

/-- Finite negative case: `r = 3, n = 8`. -/
private lemma not_good_3_8 : ¬ IsRGood 3 8 := by
  apply not_isRGood_of_iterShadow_gt 3 8 (by omega) (by omega)
  rw [← iterShadowFast_eq (B := 15) (by decide)]
  decide

/-- Finite negative cases: `4 ≤ r ≤ 10` and `n = 2 * r + 4`. -/
private lemma not_good_4_to_10 (r : ℕ) (hr1 : 4 ≤ r) (hr2 : r ≤ 10) : ¬ IsRGood r (2 * r + 4) := by
  interval_cases r
  all_goals
    apply not_isRGood_of_iterShadow_gt _ _ (by omega) (by omega)
    rw [← iterShadowFast_eq (B := 30) (by decide)]
    decide

/-- **Main Theorem (Erdős Problem #776):**
For every integer `r ≥ 2`:
- Every `n > n0 r` is `r`-good (`IsRGood r n`).
- For every `r ≥ 3`, `n0 r` is NOT `r`-good (`¬ IsRGood r (n0 r)`).
- For `r = 2`, `n0 2 = 3`, and no nonempty antichain in `2^[Fin 3]` has `3 - 3 = 0` distinct set sizes. -/
theorem erdos_776 (r : ℕ) (hr : 2 ≤ r) :
    (∀ n, n0 r < n → IsRGood r n) ∧
    (3 ≤ r → ¬ IsRGood r (n0 r)) ∧
    (r = 2 → ¬ ∃ ℱ : Finset (Finset (Fin 3)), ℱ.Nonempty ∧ (ℱ.image Finset.card).card = 3 - 3) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: ∀ n > n0 r, IsRGood r n
    intro n hn
    by_cases hr2 : r = 2
    · subst hr2
      have hn4 : 4 ≤ n := by unfold n0 at hn; simp at hn; omega
      rcases le_or_gt n 8 with h8 | h8
      · exact good_r2_small n hn4 h8
      · rcases le_or_gt n 13 with h13 | h13
        · exact isRGood_mono_r (by omega : 2 ≤ 3) (good_r3_small n (by omega) h13)
        · exact isRGood_mono_r (by omega : 2 ≤ 4) (good_ge_2r_plus_6 4 n (by omega) (by omega))
    · by_cases hr3 : r = 3
      · subst hr3
        have hn9 : 9 ≤ n := by unfold n0 at hn; simp at hn; omega
        rcases le_or_gt n 13 with h13 | h13
        · exact good_r3_small n hn9 h13
        · exact isRGood_mono_r (by omega : 3 ≤ 4) (good_ge_2r_plus_6 4 n (by omega) (by omega))
      · by_cases hr10 : r ≤ 10
        · have hn_ge : 2 * r + 5 ≤ n := by unfold n0 at hn; simp [hr2, hr3, hr10] at hn; omega
          rcases eq_or_lt_of_le hn_ge with rfl | hgt
          · exact good_4_to_10_exact r (by omega) hr10
          · exact good_ge_2r_plus_6 r n (by omega) (by omega)
        · have hn_ge : 2 * r + 6 ≤ n := by unfold n0 at hn; simp [hr2, hr3, hr10] at hn; omega
          exact good_ge_2r_plus_6 r n (by omega) hn_ge
  · -- Part 2: 3 ≤ r → ¬ IsRGood r (n0 r)
    intro hr3
    by_cases h3 : r = 3
    · subst h3; unfold n0; simpa using not_good_3_8
    · by_cases h10 : r ≤ 10
      · have hn0 : n0 r = 2 * r + 4 := by unfold n0; split_ifs <;> omega
        rw [hn0]; exact not_good_4_to_10 r (by omega) h10
      · have hn0 : n0 r = 2 * r + 5 := by unfold n0; split_ifs <;> omega
        rw [hn0]; exact not_good_2r_plus_5 r (by omega)
  · -- Part 3: r = 2, no nonempty family in 2^[Fin 3] has 0 distinct sizes
    rintro _ ⟨ℱ, hne, hcard⟩
    have hpos : 0 < (ℱ.image Finset.card).card := Finset.card_pos.mpr (hne.image Finset.card)
    omega

#print axioms erdos_776

end Erdos776
