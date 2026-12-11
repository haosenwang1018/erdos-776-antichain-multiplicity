module

public import Erdos776.DGH
public import Erdos776.ShadowIdentities
public import Erdos776.ExplicitAntichain
public import Erdos776.LowerBound

@[expose] public section

attribute [-instance] instDecidableEqFin

open Finset Nat
open scoped FinsetFamily

namespace Erdos776

/-! ## Upper Bound: Lemma 3 (`bSeq r 2 ≤ (r + 5).choose 2`) and Proposition 2 (`IsRGood r n` for `n ≥ 2r + 6`) -/

/-- General `t`-term cascade sum `∑ i < t, (a i).choose (k - i)`. -/
def cascadeSum (a : ℕ → ℕ) (k t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range t, (a i).choose (k - i)

lemma cascadeSum_zero (a : ℕ → ℕ) (k : ℕ) : cascadeSum a k 0 = 0 := by
  simp [cascadeSum]

lemma cascadeSum_succ (a : ℕ → ℕ) (k t : ℕ) :
    cascadeSum a k (t + 1) = cascadeSum a k t + (a t).choose (k - t) := by
  simp [cascadeSum, Finset.sum_range_succ]

lemma cascadeSum_succ' (a : ℕ → ℕ) (k t : ℕ) :
    cascadeSum a k (t + 1) = (a 0).choose k + cascadeSum (fun i => a (i + 1)) (k - 1) t := by
  unfold cascadeSum
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  omega

/-- Strict upper bound on `cascadeSum a k t + rem` when `a` is strictly decreasing. -/
lemma cascadeSum_add_lt {a : ℕ → ℕ} {k t rem b : ℕ}
    (htk : t ≤ k)
    (hdec : ∀ i, i + 1 < t → a (i + 1) < a i)
    (hfirst : 0 < t → a 0 < b)
    (hrem : if 0 < t then rem < (a (t - 1)).choose (k - t) else rem < b.choose k) :
    cascadeSum a k t + rem < b.choose k := by
  induction t generalizing a k b with
  | zero =>
    simp only [cascadeSum_zero, zero_add, lt_self_iff_false, ↓reduceIte] at hrem ⊢
    exact hrem
  | succ t' ih =>
    rw [cascadeSum_succ', add_assoc]
    have hlt_tail : cascadeSum (fun i => a (i + 1)) (k - 1) t' + rem < (a 0).choose (k - 1) := by
      apply ih (by omega)
      · intro i hi; exact hdec (i + 1) (by omega)
      · intro ht'; exact hdec 0 (by omega)
      · split_ifs with ht'
        · simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel] at hrem
          have h1 : t' - 1 + 1 = t' := by omega
          have h2 : k - 1 - t' = k - (t' + 1) := by omega
          simpa [h1, h2] using hrem
        · simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel] at hrem
          have ht0 : t' = 0 := by omega
          subst ht0
          simpa using hrem
    have hpa := choose_add_one_eq (a 0) k (by omega)
    have hle : (a 0 + 1).choose k ≤ b.choose k := Nat.choose_le_choose k (hfirst (Nat.succ_pos t'))
    omega

/-- Exact `lowerShadow` of `cascadeSum a k t + rem` for any strictly decreasing `a`. -/
lemma lowerShadow_cascadeSum_add {a : ℕ → ℕ} {k t rem : ℕ}
    (htk : t ≤ k)
    (hdec : ∀ i, i + 1 < t → a (i + 1) < a i)
    (hge : ∀ i < t, k - i ≤ a i)
    (hrem : ∀ (_ : 0 < t), rem < (a (t - 1)).choose (k - t)) :
    lowerShadow (cascadeSum a k t + rem) k =
      cascadeSum a (k - 1) t + lowerShadow rem (k - t) := by
  induction t generalizing a k with
  | zero => simp [cascadeSum]
  | succ t' ih =>
    rw [cascadeSum_succ', cascadeSum_succ', add_assoc]
    have hlt_tail : cascadeSum (fun i => a (i + 1)) (k - 1) t' + rem < (a 0).choose (k - 1) := by
      apply cascadeSum_add_lt (by omega)
      · intro i hi; exact hdec (i + 1) (by omega)
      · intro ht'; exact hdec 0 (by omega)
      · split_ifs with ht'
        · have h1 := hrem (Nat.succ_pos t')
          have h2 : t' - 1 + 1 = t' := by omega
          have h3 : k - 1 - t' = k - (t' + 1) := by omega
          simpa [h2, h3] using h1
        · have ht0 : t' = 0 := by omega
          subst ht0
          simpa using hrem (Nat.succ_pos 0)
    have ha0 : k ≤ a 0 := by simpa using hge 0 (Nat.succ_pos t')
    rw [lowerShadow_add_choose (by omega) ha0 hlt_tail]
    have hih := ih (a := fun i => a (i + 1)) (k := k - 1) (by omega)
      (fun i hi => hdec (i + 1) (by omega))
      (fun i hi => by
        have := hge (i + 1) (by omega)
        have hsub : k - 1 - i = k - (i + 1) := by omega
        rwa [hsub])
      (fun ht' => by
        have h1 := hrem (Nat.succ_pos t')
        have h2 : t' - 1 + 1 = t' := by omega
        have h3 : k - 1 - t' = k - (t' + 1) := by omega
        simpa [h2, h3] using h1)
    rw [hih, show k - 1 - t' = k - (t' + 1) by omega, add_assoc]

/-- Top indices of the peeled cascade for `bSeq r j`: `aTop r i = r + 3 - 2 * i`. -/
def aTop (r i : ℕ) : ℕ := r + 3 - 2 * i

/-- Exponentially growing deficit lower bound `cVal t = 120 * 2 ^ (t - 5)` for `t ≥ 5`. -/
def cVal (t : ℕ) : ℕ := 120 * 2 ^ (t - 5)

lemma cVal_ge_eight_mul (t : ℕ) (ht : 5 ≤ t) : 8 * t ≤ cVal t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero => simp [cVal]
  | succ d ih =>
    have h1 : cVal (5 + (d + 1)) = 2 * cVal (5 + d) := by
      simp [cVal, show 5 + (d + 1) - 5 = (5 + d - 5) + 1 by omega, pow_succ]
      ring
    have h2 := ih (by omega)
    omega

/-- Simple cubic lower bound: for `12 ≤ a` and `b ≤ 2 * a`, `b < a.choose 3`. -/
lemma lt_choose_three {a b : ℕ} (ha : 12 ≤ a) (hab : b ≤ 2 * a) : b < a.choose 3 := by
  have h6 := six_mul_choose_three a
  have h1 : 10 ≤ a - 2 := by omega
  have h2 : 11 ≤ a - 1 := by omega
  have h3 : 110 ≤ (a - 1) * (a - 2) := Nat.mul_le_mul h2 h1
  have h4 : 110 * a ≤ a * (a - 1) * (a - 2) := by
    rw [mul_assoc, mul_comm 110 a]; exact Nat.mul_le_mul_left a h3
  omega

/-- Exact 5-step peel-off: `bSeq r (r - 3) ≤ cascadeSum (aTop r) (r - 3) 5 + (r - 120)` for `r ≥ 27`. -/
lemma bSeq_rm3_le (r : ℕ) (hr : 27 ≤ r) :
    bSeq r (r - 3) ≤ cascadeSum (aTop r) (r - 3) 5 + (r - 120) := by
  -- Step 1: bSeq r (r + 1) = (r + 3).choose (r + 1) + (r - 3)
  have hb1 : bSeq r (r + 1) = (r + 3).choose (r + 1) + (r - 3) := by
    rw [bSeq_step r (r + 1) le_rfl, show bSeq r (r + 2) = r by simp [bSeq, iterShadow]]
    have hsm := lowerShadow_small_closed (m := r) (k := r + 2) (by omega)
    have hch := two_mul_choose_two (r + 3)
    have hsym : (r + 3).choose (r + 1) = (r + 3).choose 2 := by
      rw [← Nat.choose_symm (by omega : r + 1 ≤ r + 3)]; congr 1; omega
    rw [hsym]
    zify [show r ≤ 2 * (r + 2) + 1 by omega, show 3 ≤ r by omega, show 1 ≤ r + 3 by omega] at hsm hch ⊢
    nlinarith
  -- Step 2: bSeq r r = (r + 3).choose r + (r + 1).choose (r - 1) + (r - 6)
  have hb2 : bSeq r r = (r + 3).choose r + (r + 1).choose (r - 1) + (r - 6) := by
    rw [bSeq_step r r (by omega), hb1]
    have hlt : r - 3 < (r + 3).choose r := by
      have hsym : (r + 3).choose r = (r + 3).choose 3 := by
        rw [← Nat.choose_symm (by omega : r ≤ r + 3)]; congr 1; omega
      rw [hsym]; exact lt_choose_three (by omega) (by omega)
    rw [lowerShadow_add_choose (by omega) (by omega) (by simpa using hlt), Nat.add_sub_cancel]
    have hsm := lowerShadow_small_closed (m := r - 3) (k := r) (by omega)
    have hch := two_mul_choose_two (r + 1)
    have hsym : (r + 1).choose (r - 1) = (r + 1).choose 2 := by
      rw [← Nat.choose_symm (by omega : r - 1 ≤ r + 1)]; congr 1; omega
    rw [hsym]
    zify [show r - 3 ≤ 2 * r + 1 by omega, show 3 ≤ r by omega, show 6 ≤ r by omega, show 1 ≤ r + 1 by omega] at hsm hch ⊢
    nlinarith
  -- Step 3: bSeq r (r - 1) = C(r+3,r-1) + C(r+1,r-2) + C(r-1,r-3) + (r - 10)
  have hb3 : bSeq r (r - 1) =
      (r + 3).choose (r - 1) + (r + 1).choose (r - 2) + (r - 1).choose (r - 3) + (r - 10) := by
    rw [bSeq_step r (r - 1) (by omega), show r - 1 + 1 = r by omega, hb2, add_assoc]
    have hlt2 : r - 6 < (r + 1).choose (r - 2) := by
      have hsym : (r + 1).choose (r - 2) = (r + 1).choose 3 := by
        rw [← Nat.choose_symm (by omega : r - 2 ≤ r + 1)]; congr 1; omega
      rw [hsym]; exact lt_choose_three (by omega) (by omega)
    have hlt1 : (r + 1).choose (r - 1) + (r - 6) < (r + 3).choose (r - 1) := by
      have h1 := choose_add_one_eq (r + 1) (r - 1) (by omega)
      have h2 : (r + 2).choose (r - 1) ≤ (r + 3).choose (r - 1) := Nat.choose_le_choose _ (by omega)
      rw [show r + 1 + 1 = r + 2 by omega, show r - 1 - 1 = r - 2 by omega] at h1; omega
    rw [lowerShadow_add_choose (by omega) (by omega) hlt1]
    rw [lowerShadow_add_choose (by omega) (by omega) (by simpa [show r - 1 - 1 = r - 2 by omega] using hlt2)]
    rw [show r - 1 - 1 = r - 2 by omega]
    have hsm := lowerShadow_small_closed (m := r - 6) (k := r - 2) (by omega)
    have hch := two_mul_choose_two (r - 1)
    have hsym : (r - 1).choose (r - 3) = (r - 1).choose 2 := by
      rw [← Nat.choose_symm (by omega : r - 3 ≤ r - 1)]; congr 1; omega
    rw [hsym]
    zify [show r - 6 ≤ 2 * (r - 2) + 1 by omega, show 6 ≤ r by omega, show 10 ≤ r by omega,
          show 1 ≤ r by omega, show 1 ≤ r - 1 by omega, show 2 ≤ r by omega] at hr hsm hch ⊢
    nlinarith
  -- Step 4: bSeq r (r - 2) = C(r+3,r-2) + C(r+1,r-3) + C(r-1,r-4) + C(r-3,r-5) + (r - 21)
  have hb4 : bSeq r (r - 2) =
      (r + 3).choose (r - 2) + (r + 1).choose (r - 3) + (r - 1).choose (r - 4) +
      (r - 3).choose (r - 5) + (r - 21) := by
    rw [bSeq_step r (r - 2) (by omega), show r - 2 + 1 = r - 1 by omega, hb3]
    have hlt3 : r - 10 < (r - 1).choose (r - 4) := by
      have hsym : (r - 1).choose (r - 4) = (r - 1).choose 3 := by
        rw [← Nat.choose_symm (by omega : r - 4 ≤ r - 1)]; congr 1; omega
      rw [hsym]; exact lt_choose_three (by omega) (by omega)
    have hlt2 : (r - 1).choose (r - 3) + (r - 10) < (r + 1).choose (r - 3) := by
      have h1 := choose_add_one_eq (r - 1) (r - 3) (by omega)
      have h2 : r.choose (r - 3) ≤ (r + 1).choose (r - 3) := Nat.choose_le_choose _ (by omega)
      rw [show r - 1 + 1 = r by omega, show r - 3 - 1 = r - 4 by omega] at h1; omega
    have hlt1 : (r + 1).choose (r - 2) + ((r - 1).choose (r - 3) + (r - 10)) < (r + 3).choose (r - 2) := by
      have h1 := choose_add_one_eq (r + 1) (r - 2) (by omega)
      have h2 : (r + 2).choose (r - 2) ≤ (r + 3).choose (r - 2) := Nat.choose_le_choose _ (by omega)
      rw [show r + 1 + 1 = r + 2 by omega, show r - 2 - 1 = r - 3 by omega] at h1; omega
    have hass :
        (r + 3).choose (r - 1) + (r + 1).choose (r - 2) + (r - 1).choose (r - 3) + (r - 10) =
        (r + 3).choose (r - 1) + ((r + 1).choose (r - 2) + ((r - 1).choose (r - 3) + (r - 10))) := by omega
    rw [hass]
    rw [lowerShadow_add_choose (by omega) (by omega) (by simpa [show r - 1 - 1 = r - 2 by omega] using hlt1)]
    rw [show r - 1 - 1 = r - 2 by omega]
    rw [lowerShadow_add_choose (by omega) (by omega) (by simpa [show r - 2 - 1 = r - 3 by omega] using hlt2)]
    rw [show r - 2 - 1 = r - 3 by omega]
    rw [lowerShadow_add_choose (by omega) (by omega) (by simpa [show r - 3 - 1 = r - 4 by omega] using hlt3)]
    rw [show r - 3 - 1 = r - 4 by omega]
    have hsm := lowerShadow_small_closed (m := r - 10) (k := r - 4) (by omega)
    have hch := two_mul_choose_two (r - 3)
    have hsym : (r - 3).choose (r - 5) = (r - 3).choose 2 := by
      rw [← Nat.choose_symm (by omega : r - 5 ≤ r - 3)]; congr 1; omega
    rw [hsym]
    have halg : lowerShadow (r - 10) (r - 4) + r = (r - 3).choose 2 + (r - 21) := by
      clear * - hr hsm hch
      zify [show r - 10 ≤ 2 * (r - 4) + 1 by omega, show 10 ≤ r by omega, show 21 ≤ r by omega,
            show 3 ≤ r by omega, show 4 ≤ r by omega, show 1 ≤ r - 3 by omega] at hsm hch ⊢
      nlinarith
    omega
  -- Step 5: bSeq r (r - 3) ≤ cascadeSum (aTop r) (r - 3) 5 + (r - 120)
  have hcs5 : cascadeSum (aTop r) (r - 3) 5 =
      (r + 3).choose (r - 3) + (r + 1).choose (r - 4) + (r - 1).choose (r - 5) +
      (r - 3).choose (r - 6) + (r - 5).choose (r - 7) := by
    simp only [cascadeSum, aTop, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have e0 : r + 3 - 2 * 0 = r + 3 := by omega
    have e1 : r + 3 - 2 * 1 = r + 1 := by omega
    have e2 : r + 3 - 2 * 2 = r - 1 := by omega
    have e3 : r + 3 - 2 * 3 = r - 3 := by omega
    have e4 : r + 3 - 2 * 4 = r - 5 := by omega
    have f0 : r - 3 - 0 = r - 3 := by omega
    have f1 : r - 3 - 1 = r - 4 := by omega
    have f2 : r - 3 - 2 = r - 5 := by omega
    have f3 : r - 3 - 3 = r - 6 := by omega
    have f4 : r - 3 - 4 = r - 7 := by omega
    rw [e0, e1, e2, e3, e4, f0, f1, f2, f3, f4]
  rw [hcs5, bSeq_step r (r - 3) (by omega), show r - 3 + 1 = r - 2 by omega, hb4]
  have hlt4 : r - 21 < (r - 3).choose (r - 6) := by
    have hsym : (r - 3).choose (r - 6) = (r - 3).choose 3 := by
      rw [← Nat.choose_symm (by omega : r - 6 ≤ r - 3)]; congr 1; omega
    rw [hsym]; exact lt_choose_three (by omega) (by omega)
  have hlt3 : (r - 3).choose (r - 5) + (r - 21) < (r - 1).choose (r - 5) := by
    have h1 := choose_add_one_eq (r - 3) (r - 5) (by omega)
    have h2 : (r - 2).choose (r - 5) ≤ (r - 1).choose (r - 5) := Nat.choose_le_choose _ (by omega)
    rw [show r - 3 + 1 = r - 2 by omega, show r - 5 - 1 = r - 6 by omega] at h1; omega
  have hlt2 : (r - 1).choose (r - 4) + ((r - 3).choose (r - 5) + (r - 21)) < (r + 1).choose (r - 4) := by
    have h1 := choose_add_one_eq (r - 1) (r - 4) (by omega)
    have h2 : r.choose (r - 4) ≤ (r + 1).choose (r - 4) := Nat.choose_le_choose _ (by omega)
    rw [show r - 1 + 1 = r by omega, show r - 4 - 1 = r - 5 by omega] at h1; omega
  have hlt1 : (r + 1).choose (r - 3) + ((r - 1).choose (r - 4) + ((r - 3).choose (r - 5) + (r - 21))) <
      (r + 3).choose (r - 3) := by
    have h1 := choose_add_one_eq (r + 1) (r - 3) (by omega)
    have h2 : (r + 2).choose (r - 3) ≤ (r + 3).choose (r - 3) := Nat.choose_le_choose _ (by omega)
    rw [show r + 1 + 1 = r + 2 by omega, show r - 3 - 1 = r - 4 by omega] at h1; omega
  have hass :
      (r + 3).choose (r - 2) + (r + 1).choose (r - 3) + (r - 1).choose (r - 4) + (r - 3).choose (r - 5) + (r - 21) =
      (r + 3).choose (r - 2) + ((r + 1).choose (r - 3) + ((r - 1).choose (r - 4) + ((r - 3).choose (r - 5) + (r - 21)))) := by omega
  rw [hass]
  rw [lowerShadow_add_choose (by omega) (by omega) (by simpa [show r - 2 - 1 = r - 3 by omega] using hlt1)]
  rw [show r - 2 - 1 = r - 3 by omega]
  rw [lowerShadow_add_choose (by omega) (by omega) (by simpa [show r - 3 - 1 = r - 4 by omega] using hlt2)]
  rw [show r - 3 - 1 = r - 4 by omega]
  rw [lowerShadow_add_choose (by omega) (by omega) (by simpa [show r - 4 - 1 = r - 5 by omega] using hlt3)]
  rw [show r - 4 - 1 = r - 5 by omega]
  rw [lowerShadow_add_choose (by omega) (by omega) (by simpa [show r - 5 - 1 = r - 6 by omega] using hlt4)]
  rw [show r - 5 - 1 = r - 6 by omega]
  have hsm := lowerShadow_small_closed (m := r - 21) (k := r - 6) (by omega)
  have hch := two_mul_choose_two (r - 5)
  have hsym : (r - 5).choose (r - 7) = (r - 5).choose 2 := by
    rw [← Nat.choose_symm (by omega : r - 7 ≤ r - 5)]; congr 1; omega
  rw [hsym]
  have halg5 : lowerShadow (r - 21) (r - 6) + r ≤ (r - 5).choose 2 + (r - 120) := by
    clear * - hr hsm hch
    rcases le_or_gt 120 r with h120 | h120
    · zify [show r - 21 ≤ 2 * (r - 6) + 1 by omega, show 21 ≤ r by omega, show 120 ≤ r by omega,
            show 5 ≤ r by omega, show 6 ≤ r by omega, show 1 ≤ r - 5 by omega] at hsm hch ⊢
      nlinarith
    · have h0 : r - 120 = 0 := by omega
      rw [h0]
      zify [show r - 21 ≤ 2 * (r - 6) + 1 by omega, show 21 ≤ r by omega,
            show 5 ≤ r by omega, show 6 ≤ r by omega, show 1 ≤ r - 5 by omega] at hsm hch ⊢
      nlinarith
  omega

/-- Arbitrary-depth peel-off: for every `t ≥ 5` with `4 * t ≤ r`,
`bSeq r (r + 2 - t) ≤ cascadeSum (aTop r) (r + 2 - t) t + (r - cVal t)`. -/
lemma bSeq_peel (r t : ℕ) (hr : 27 ≤ r) (ht : 5 ≤ t) (h4t : 4 * t ≤ r) :
    bSeq r (r + 2 - t) ≤ cascadeSum (aTop r) (r + 2 - t) t + (r - cVal t) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero =>
    simpa [cVal, show r + 2 - 5 = r - 3 by omega] using bSeq_rm3_le r hr
  | succ d ih =>
    set s := 5 + d
    have hs5 : 5 ≤ s := by omega
    have h4s : 4 * s ≤ r := by omega
    have hprev := ih (by omega) h4s
    have hstep : r + 2 - (s + 1) + 1 = r + 2 - s := by omega
    rw [show 5 + (d + 1) = s + 1 by omega, bSeq_step r (r + 2 - (s + 1)) (by omega), hstep]
    have hmono := lowerShadow_mono (r + 2 - s) hprev
    have hlt_rem : r - cVal s < (aTop r (s - 1)).choose (r + 2 - s - s) := by
      have ha_eq : aTop r (s - 1) = r + 5 - 2 * s := by unfold aTop; omega
      have hsym : (r + 5 - 2 * s).choose (r + 2 - s - s) = (r + 5 - 2 * s).choose 3 := by
        rw [← Nat.choose_symm (by omega : r + 2 - s - s ≤ r + 5 - 2 * s)]; congr 1; omega
      rw [ha_eq, hsym]
      exact lt_choose_three (by omega) (by omega)
    have hsh := lowerShadow_cascadeSum_add (a := aTop r) (k := r + 2 - s) (t := s) (rem := r - cVal s)
      (by omega)
      (fun i hi => by unfold aTop; omega)
      (fun i hi => by unfold aTop; omega)
      (fun _ => hlt_rem)
    rw [hsh] at hmono
    rw [cascadeSum_succ, show r + 2 - (s + 1) = r + 2 - s - 1 by omega]
    have h_next_a : (aTop r s).choose (r + 2 - s - 1 - s) = (r + 3 - 2 * s).choose 2 := by
      have ha : aTop r s = r + 3 - 2 * s := by unfold aTop; omega
      rw [ha, ← Nat.choose_symm (by omega : r + 2 - s - 1 - s ≤ r + 3 - 2 * s)]
      congr 1; omega
    rw [h_next_a]
    have hch := two_mul_choose_two (r + 3 - 2 * s)
    have hc_ge := cVal_ge_eight_mul s hs5
    have hc_next : cVal (s + 1) = 2 * cVal s := by
      simp [cVal, show s + 1 - 5 = (s - 5) + 1 by omega, pow_succ]
      ring
    have halg_peel : lowerShadow (r - cVal s) (r + 2 - s - s) + r ≤
        (r + 3 - 2 * s).choose 2 + (r - cVal (s + 1)) := by
      rw [show r + 2 - s - s = r + 2 - 2 * s by omega]
      rcases le_or_gt (cVal s) r with hle | hgt
      · have hsm := lowerShadow_small_closed (m := r - cVal s) (k := r + 2 - 2 * s) (by omega)
        clear * - hsm hch hc_ge hc_next hle hs5 h4s hr
        rcases le_or_gt (cVal (s + 1)) r with hle2 | hgt2
        · zify [show r - cVal s ≤ 2 * (r + 2 - 2 * s) + 1 by omega,
                show 1 ≤ r + 3 - 2 * s by omega, hle, hle2,
                show 2 * s ≤ r + 2 by omega, show 2 * s ≤ r + 3 by omega] at hsm hch hc_ge hc_next hs5 h4s ⊢
          nlinarith
        · have h0 : r - cVal (s + 1) = 0 := by omega
          rw [h0, add_zero]
          zify [show r - cVal s ≤ 2 * (r + 2 - 2 * s) + 1 by omega,
                show 1 ≤ r + 3 - 2 * s by omega, hle,
                show 2 * s ≤ r + 2 by omega, show 2 * s ≤ r + 3 by omega] at hsm hch hc_ge hc_next hs5 h4s ⊢
          nlinarith
      · have h0 : r - cVal s = 0 := by omega
        rw [h0, lowerShadow_zero_left, zero_add]
        clear * - hch hs5 h4s hr
        have h2m : 2 * (r + 3 - 2 * s) ≥ r := by omega
        have hge10 : 10 ≤ r + 3 - 2 * s := by omega
        zify [show 1 ≤ r + 3 - 2 * s by omega] at hch h2m hge10 ⊢
        nlinarith
    omega

/-- Explicit constant-tail sequence `D j` for the final descent `j = t + 2 → 3`. -/
def tailD (j : ℕ) : ℕ :=
  if j ≤ 3 then 2
  else if j = 4 then 5
  else if j = 5 then 7
  else if j = 6 then 10
  else if j = 7 then 12
  else if j = 8 then 15
  else 3 * j - 10

lemma lowerShadow_tailD_le (j : ℕ) (hj : 4 ≤ j) :
    (2 * j - 8) + lowerShadow (tailD (j + 1)) 2 ≤ tailD j := by
  rcases lt_or_ge j 9 with hlt | hge
  · interval_cases j
    · -- j = 4: D 5 = 7, lowerShadow 7 2 = 5
      have h : lowerShadow 7 2 = 5 := by decide
      simp [tailD, h]
    · -- j = 5: D 6 = 10, lowerShadow 10 2 = 5
      have h : lowerShadow 10 2 = 5 := by decide
      simp [tailD, h]
    · -- j = 6: D 7 = 12, lowerShadow 12 2 = 6
      have h : lowerShadow 12 2 = 6 := by decide
      simp [tailD, h]
    · -- j = 7: D 8 = 15, lowerShadow 15 2 = 6
      have h : lowerShadow 15 2 = 6 := by decide
      simp [tailD, h]
    · -- j = 8: D 9 = 17, lowerShadow 17 2 = 7
      have h : lowerShadow 17 2 = 7 := by decide
      simp [tailD, h]
  · -- j ≥ 9: tailD (j + 1) = 3 * j - 7 ≤ (j - 2).choose 2, so lowerShadow ≤ j - 2!
    have hDj : tailD j = 3 * j - 10 := by unfold tailD; split_ifs <;> omega
    have hDj1 : tailD (j + 1) = 3 * j - 7 := by unfold tailD; split_ifs <;> omega
    rw [hDj, hDj1]
    have hle : 3 * j - 7 ≤ (j - 2).choose 2 := by
      have hch := two_mul_choose_two (j - 2)
      zify [show 7 ≤ 3 * j by omega, show 2 ≤ j by omega, show 1 ≤ j - 2 by omega] at hch ⊢
      nlinarith
    have hsh := lowerShadow_mono 2 hle
    rw [lowerShadow_choose (by omega) (by omega), Nat.choose_one_right] at hsh
    omega

set_option maxHeartbeats 800000 in
/-- **Lemma 3 (Asymptotic, `r ≥ 27`):** `bSeq r 2 ≤ (r + 5).choose 2`.
100% pure `ℕ` combinatorial proof via dynamic-depth peel-off `bSeq_peel` + `explicit_antichain_inner` + `dgh_necessary`. -/
lemma bSeq_two_le_of_ge27 (r : ℕ) (hr : 27 ≤ r) : bSeq r 2 ≤ (r + 5).choose 2 := by
  classical
  -- Step 1: Choose the least t ≥ 5 with r ≤ cVal t.
  have hex : ∃ t, 5 ≤ t ∧ r ≤ cVal t := by
    refine ⟨r + 5, by omega, ?_⟩
    unfold cVal
    rw [Nat.add_sub_cancel]
    have hpow : r < 2 ^ r := Nat.lt_two_pow_self
    omega
  let t := Nat.find hex
  have ht_spec : 5 ≤ t ∧ r ≤ cVal t := Nat.find_spec hex
  have ht5 : 5 ≤ t := ht_spec.1
  have hrc : r ≤ cVal t := ht_spec.2
  -- Show 4 * t ≤ r and 6 * t ≤ r + 10 (in fact 5 * t ≤ r + 3).
  have h4t : 4 * t ≤ r := by
    rcases eq_or_lt_of_le ht5 with heq | hgt
    · rw [← heq]; omega
    · have hmin : ¬ (5 ≤ t - 1 ∧ r ≤ cVal (t - 1)) := Nat.find_min hex (by omega)
      have hlt : cVal (t - 1) < r := by omega
      have hpow : t - 5 ≤ 2 ^ (t - 1 - 5) := by
        rw [show t - 1 - 5 = t - 6 by omega]
        have := Nat.lt_two_pow_self (n := t - 6)
        omega
      unfold cVal at hlt
      omega
  have h6t : 6 * t ≤ r + 5 := by
    rcases eq_or_lt_of_le ht5 with heq | hgt
    · rw [← heq]; omega
    · have hmin : ¬ (5 ≤ t - 1 ∧ r ≤ cVal (t - 1)) := Nat.find_min hex (by omega)
      have hlt : cVal (t - 1) < r := by omega
      have hpow : t - 5 ≤ 2 ^ (t - 1 - 5) := by
        rw [show t - 1 - 5 = t - 6 by omega]
        have := Nat.lt_two_pow_self (n := t - 6)
        omega
      unfold cVal at hlt
      omega
  -- Step 2: At j = r + 2 - t, tail r - cVal t = 0!
  have hbase0 : bSeq r (r + 2 - t) ≤ cascadeSum (aTop r) (r + 2 - t) t := by
    have h := bSeq_peel r t hr ht5 h4t
    rwa [show r - cVal t = 0 by omega, add_zero] at h
  -- One step to j = r + 1 - t:
  have hbase1 : bSeq r (r + 1 - t) ≤ cascadeSum (aTop r) (r + 1 - t) t + r := by
    rw [bSeq_step r (r + 1 - t) (by omega), show r + 1 - t + 1 = r + 2 - t by omega]
    have hmono := lowerShadow_mono (r + 2 - t) hbase0
    have hsh := lowerShadow_cascadeSum_add (a := aTop r) (k := r + 2 - t) (t := t) (rem := 0)
      (by omega) (fun i hi => by unfold aTop; omega) (fun i hi => by unfold aTop; omega)
      (fun _ => Nat.choose_pos (by unfold aTop; omega))
    rw [add_zero, lowerShadow_zero_left, add_zero] at hsh
    rw [hsh, show r + 2 - t - 1 = r + 1 - t by omega] at hmono
    omega
  -- Step 3: Apply explicit_antichain_inner on m = r + 4 - 2 * t!
  set m := r + 4 - 2 * t
  have hm18 : 18 ≤ m := by omega
  have hrm : r ≤ 2 * m - 5 := by omega
  have hrm2 : r ≤ ((m + 1) / 2).choose 2 := by
    have hch := two_mul_choose_two ((m + 1) / 2)
    have h2 : 2 * ((m + 1) / 2) ≥ m := by omega
    have hge : 11 ≤ (m + 1) / 2 := by
      rcases eq_or_lt_of_le ht5 with heq | hgt
      · omega
      · have hmin : ¬ (5 ≤ t - 1 ∧ r ≤ cVal (t - 1)) := Nat.find_min hex (by omega)
        have hlt : cVal (t - 1) < r := by omega
        have hpow : t - 5 ≤ 2 ^ (t - 1 - 5) := by
          rw [show t - 1 - 5 = t - 6 by omega]
          have := Nat.lt_two_pow_self (n := t - 6); omega
        unfold cVal at hlt
        omega
    -- Check 3 * m ≥ 2 * r (so 3 * ((m + 1) / 2) ≥ r, and since (m + 1) / 2 ≥ 11, ((m+1)/2)*((m+1)/2 - 1) ≥ 2*r!)
    have hm3 : 3 * m ≥ 2 * r := by omega
    zify [show 1 ≤ (m + 1) / 2 by omega] at hch h2 hge hm3 ⊢
    nlinarith
  obtain ⟨𝒢, hGanti, hGmult⟩ := explicit_antichain_inner m r hm18 hrm hrm2
  let wProf : ℕ → ℕ := fun k => if 3 ≤ k ∧ k ≤ m - 3 then r else 0
  have hGprof : ∀ k ≤ m, wProf k ≤ (𝒢.filter (fun A => A.card = k)).card := by
    intro k hk; unfold wProf
    split_ifs with h
    · exact hGmult k h.1 h.2
    · exact Nat.zero_le _
  have hw_bound : ∀ k ≤ m, shadowRec m wProf k ≤ m.choose k := dgh_necessary hGanti hGprof
  have hw_top : shadowRec m wProf (m - 3) = r := by
    have hz : ∀ s, s ≤ 2 → shadowRec m wProf (m - s) = 0 := by
      intro s
      induction s with
      | zero => intro _; rw [Nat.sub_zero, shadowRec_top]; simp [wProf]; omega
      | succ s ihs =>
        intro hs
        rw [shadowRec_step m wProf (by omega), show m - (s + 1) + 1 = m - s by omega,
            ihs (by omega), lowerShadow_zero_left]
        simp [wProf]; omega
    rw [shadowRec_step m wProf (by omega)]
    have h1 := hz 2 le_rfl
    rw [show m - 2 = m - 3 + 1 by omega] at h1
    rw [h1, lowerShadow_zero_left]
    simp [wProf]; omega
  -- Step 4: Downward induction from j = r + 1 - t down to j = t + 3:
  -- bSeq r j ≤ cascadeSum (aTop r) j t + shadowRec m wProf (j - t)
  have hdown1 : ∀ d, d ≤ r + 1 - 2 * t - 3 →
      let j := r + 1 - t - d
      bSeq r j ≤ cascadeSum (aTop r) j t + shadowRec m wProf (j - t) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero, show r + 1 - t - t = m - 3 by omega, hw_top]
      exact hbase1
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      set j := r + 1 - t - (d + 1)
      have hj1 : j + 1 = r + 1 - t - d := by omega
      dsimp only at hprev ⊢
      rw [← hj1] at hprev
      rw [bSeq_step r j (by omega)]
      have hmono := lowerShadow_mono (j + 1) hprev
      have hrem_lt : shadowRec m wProf (j + 1 - t) < (aTop r (t - 1)).choose (j + 1 - t) := by
        have h1 := hw_bound (j + 1 - t) (by omega)
        have ha : aTop r (t - 1) = m + 1 := by unfold aTop; omega
        rw [ha]
        have h2 := choose_add_one_eq m (j + 1 - t) (by omega)
        have hpos : 1 ≤ m.choose (j + 1 - t - 1) := Nat.choose_pos (by omega)
        omega
      have hsh := lowerShadow_cascadeSum_add (a := aTop r) (k := j + 1) (t := t)
        (rem := shadowRec m wProf (j + 1 - t))
        (by omega) (fun i hi => by unfold aTop; omega) (fun i hi => by unfold aTop; omega)
        (fun _ => hrem_lt)
      rw [hsh, Nat.add_sub_cancel] at hmono
      have hw_step : shadowRec m wProf (j - t) =
          lowerShadow (shadowRec m wProf (j + 1 - t)) (j + 1 - t) + r := by
        rw [shadowRec_step m wProf (by omega), show j - t + 1 = j + 1 - t by omega]
        simp [wProf]; omega
      omega
  have ht3 : bSeq r (t + 3) ≤ cascadeSum (aTop r) (t + 3) t + m.choose 3 := by
    have h1 := hdown1 (r + 1 - 2 * t - 3) le_rfl
    simp only [show r + 1 - t - (r + 1 - 2 * t - 3) = t + 3 by omega,
               show t + 3 - t = 3 by omega] at h1
    have h2 := hw_bound 3 (by omega)
    omega
  -- Step 5: One step from j = t + 3 to j = t + 2:
  have ht2 : bSeq r (t + 2) ≤
      cascadeSum (aTop r) (t + 2) (t - 1) + (r + 10 - 2 * (t + 2)).choose 3 + tailD (t + 2) := by
    rw [bSeq_step r (t + 2) (by omega), show t + 2 + 1 = t + 3 by omega]
    have hmono := lowerShadow_mono (t + 3) ht3
    have hrem_lt : m.choose 3 < (aTop r (t - 1)).choose (t + 3 - t) := by
      have ha : aTop r (t - 1) = m + 1 := by unfold aTop; omega
      rw [ha, show t + 3 - t = 3 by omega, choose_add_one_eq m 3 (by omega), show 3 - 1 = 2 by omega]
      have hpos : 1 ≤ m.choose 2 := Nat.choose_pos (by omega)
      omega
    have hsh := lowerShadow_cascadeSum_add (a := aTop r) (k := t + 3) (t := t) (rem := m.choose 3)
      (by omega) (fun i hi => by unfold aTop; omega) (fun i hi => by unfold aTop; omega)
      (fun _ => hrem_lt)
    rw [hsh, show t + 3 - 1 = t + 2 by omega, show t + 3 - t = 3 by omega,
        lowerShadow_choose (by omega) (by omega), show 3 - 1 = 2 by omega] at hmono
    have hcs_split : cascadeSum (aTop r) (t + 2) t =
        cascadeSum (aTop r) (t + 2) (t - 1) + (m + 1).choose 3 := by
      have hts : t = (t - 1) + 1 := by omega
      rw [show cascadeSum (aTop r) (t + 2) t = cascadeSum (aTop r) (t + 2) ((t - 1) + 1) by rw [← hts],
          cascadeSum_succ]
      congr 1
      have ha : aTop r (t - 1) = m + 1 := by unfold aTop; omega
      rw [ha, show t + 2 - (t - 1) = 3 by omega]
    rw [hcs_split] at hmono
    -- Pascal twice: (m + 2).choose 3 = (m + 1).choose 3 + m.choose 2 + m!
    have hp1 : (m + 2).choose 3 = (m + 1).choose 2 + (m + 1).choose 3 :=
      choose_add_one_eq (m + 1) 3 (by omega)
    have hp2 : (m + 1).choose 2 = m.choose 1 + m.choose 2 :=
      choose_add_one_eq m 2 (by omega)
    rw [Nat.choose_one_right] at hp2
    have hm_eq : r + 10 - 2 * (t + 2) = m + 2 := by omega
    rw [hm_eq]
    have htail_le : 2 * t - 4 ≤ tailD (t + 2) := by
      unfold tailD
      split_ifs <;> omega
    omega
  -- Step 6: Uniform downward induction from j = t + 2 down to j = 3:
  have hdown2 : ∀ d, d ≤ t - 1 →
      let j := t + 2 - d
      bSeq r j ≤ cascadeSum (aTop r) j (j - 3) + (r + 10 - 2 * j).choose 3 + tailD j := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero, show t + 2 - 3 = t - 1 by omega]
      exact ht2
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      set j := t + 2 - (d + 1)
      have hj3 : 3 ≤ j := by omega
      have hj1 : j + 1 = t + 2 - d := by omega
      dsimp only at hprev ⊢
      rw [← hj1] at hprev
      rw [bSeq_step r j (by omega)]
      have hmono := lowerShadow_mono (j + 1) hprev
      -- Split cascadeSum (aTop r) (j + 1) (j - 2) + (r + 8 - 2*j).choose 3 + tailD (j + 1)
      -- as a (j - 2)-term cascade (first j - 3 terms of aTop r, then r + 8 - 2*j) + tailD (j + 1)!
      let a' : ℕ → ℕ := fun i => if i < j - 2 then aTop r i else r + 8 - 2 * j
      have hcs_eq :
          cascadeSum (aTop r) (j + 1) (j + 1 - 3) + (r + 10 - 2 * (j + 1)).choose 3 =
          cascadeSum a' (j + 1) (j - 1) := by
        have h1 : j + 1 - 3 = j - 2 := by omega
        have h2 : j - 1 = (j - 2) + 1 := by omega
        rw [h1, h2, cascadeSum_succ]
        have hsum_eq : cascadeSum (aTop r) (j + 1) (j - 2) = cascadeSum a' (j + 1) (j - 2) := by
          unfold cascadeSum
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          simp [a', hi]
        rw [hsum_eq]
        have hlast : a' (j - 2) = r + 8 - 2 * j := by simp [a']
        rw [hlast, show r + 10 - 2 * (j + 1) = r + 8 - 2 * j by omega,
            show j + 1 - (j - 2) = 3 by omega]
      rw [hcs_eq] at hmono
      have htail_lt : tailD (j + 1) < (a' (j - 1 - 1)).choose (j + 1 - (j - 1)) := by
        have hlast : a' (j - 1 - 1) = r + 8 - 2 * j := by
          have : j - 1 - 1 = j - 2 := by omega
          rw [this]; simp [a']
        rw [hlast, show j + 1 - (j - 1) = 2 by omega]
        have hch := two_mul_choose_two (r + 8 - 2 * j)
        have hDle : tailD (j + 1) ≤ 3 * j + 10 := by
          unfold tailD; split_ifs <;> omega
        have hge14 : 14 ≤ r + 8 - 2 * j := by omega
        have h3j : 3 * j + 10 ≤ 4 * (r + 8 - 2 * j) := by omega
        clear * - hch hDle hge14 h3j
        zify [show 1 ≤ r + 8 - 2 * j by omega] at hch hge14 hDle h3j ⊢
        nlinarith
      have hsh := lowerShadow_cascadeSum_add (a := a') (k := j + 1) (t := j - 1) (rem := tailD (j + 1))
        (by omega)
        (fun i hi => by
          dsimp only [a']
          unfold aTop
          split_ifs <;> omega)
        (fun i hi => by
          dsimp only [a']
          unfold aTop
          split_ifs <;> omega)
        (fun _ => htail_lt)
      rw [hsh, Nat.add_sub_cancel, show j + 1 - (j - 1) = 2 by omega] at hmono
      -- Unpack cascadeSum a' j (j - 1) = cascadeSum (aTop r) j (j - 3) + (r + 9 - 2*j).choose 3 + (r + 8 - 2*j).choose 2!
      have hunpack : cascadeSum a' j (j - 1) =
          cascadeSum (aTop r) j (j - 3) + (r + 9 - 2 * j).choose 3 + (r + 8 - 2 * j).choose 2 := by
        have h1 : j - 1 = (j - 2) + 1 := by omega
        have h2 : j - 2 = (j - 3) + 1 := by omega
        rw [h1, cascadeSum_succ, h2, cascadeSum_succ]
        have hsum_eq : cascadeSum a' j (j - 3) = cascadeSum (aTop r) j (j - 3) := by
          unfold cascadeSum
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          have hlt : i < j - 2 := by omega
          simp [a', hlt]
        rw [hsum_eq]
        have ha1 : a' (j - 3) = r + 9 - 2 * j := by
          have hlt : j - 3 < j - 2 := by omega
          simp [a', hlt, aTop]; omega
        have ha2 : a' (j - 2) = r + 8 - 2 * j := by simp [a']
        rw [show j - 3 + 1 = j - 2 by omega, ha1, ha2, show j - (j - 3) = 3 by omega, show j - (j - 2) = 2 by omega]
      rw [hunpack] at hmono
      -- Pascal twice: (r + 10 - 2*j).choose 3 = (r + 9 - 2*j).choose 3 + (r + 8 - 2*j).choose 2 + (r + 8 - 2*j)!
      have hp1 : (r + 10 - 2 * j).choose 3 = (r + 9 - 2 * j).choose 2 + (r + 9 - 2 * j).choose 3 := by
        have := choose_add_one_eq (r + 9 - 2 * j) 3 (by omega)
        rwa [show r + 9 - 2 * j + 1 = r + 10 - 2 * j by omega] at this
      have hp2 : (r + 9 - 2 * j).choose 2 = (r + 8 - 2 * j).choose 1 + (r + 8 - 2 * j).choose 2 := by
        have := choose_add_one_eq (r + 8 - 2 * j) 2 (by omega)
        rwa [show r + 8 - 2 * j + 1 = r + 9 - 2 * j by omega] at this
      rw [Nat.choose_one_right] at hp2
      rcases eq_or_lt_of_le hj3 with hj_eq | hj4
      · -- j = 3: tailD 4 = 5, lowerShadow 5 2 = 4, and 4 + r = (r + 2) + 2!
        have hD4 : tailD (j + 1) = 5 := by rw [← hj_eq]; decide
        have hsh5 : lowerShadow 5 2 = 4 := by decide
        have hD3 : tailD j = 2 := by rw [← hj_eq]; decide
        rw [hD4, hsh5] at hmono
        rw [hD3]
        omega
      · have htd := lowerShadow_tailD_le j (by omega)
        omega
  -- Step 7: Evaluate at j = 3 (d = t - 1) and take final step to j = 2!
  have hb3 : bSeq r 3 ≤ (r + 4).choose 3 + 2 := by
    have h1 := hdown2 (t - 1) le_rfl
    simp only [show t + 2 - (t - 1) = 3 by omega, Nat.sub_self, cascadeSum_zero, zero_add,
               show r + 10 - 2 * 3 = r + 4 by omega, show tailD 3 = 2 by decide] at h1
    exact h1
  rw [bSeq_step r 2 (by omega)]
  change lowerShadow (bSeq r 3) 3 + r ≤ (r + 5).choose 2
  have hmono := lowerShadow_mono 3 hb3
  have hlt2 : 2 < (r + 4).choose 2 := by
    have hch := two_mul_choose_two (r + 4)
    clear * - hr hch
    zify [show 1 ≤ r + 4 by omega] at hch ⊢; nlinarith
  rw [lowerShadow_add_choose (by omega) (by omega) hlt2] at hmono
  have hsh2 : lowerShadow 2 2 = 3 := by decide
  rw [show 3 - 1 = 2 by omega, hsh2] at hmono
  have hp : (r + 5).choose 2 = (r + 4).choose 1 + (r + 4).choose 2 :=
    choose_add_one_eq (r + 4) 2 (by omega)
  rw [Nat.choose_one_right] at hp
  omega

/-- **Lemma 3 (Full, all `r ≥ 4`):** `bSeq r 2 ≤ (r + 5).choose 2`. -/
theorem bSeq_two_le (r : ℕ) (hr : 4 ≤ r) : bSeq r 2 ≤ (r + 5).choose 2 := by
  rcases lt_or_ge r 27 with hlt | hge
  · interval_cases r
    all_goals
      unfold bSeq
      rw [← iterShadowFast_eq (B := 40) (by decide)]
      decide
  · exact bSeq_two_le_of_ge27 r hge

/-- Monotonicity of `IsRGood` in `r`: if `r ≤ r'` and `IsRGood r' n`, then `IsRGood r n`. -/
lemma isRGood_mono_r {r r' n : ℕ} (hrr : r ≤ r') (hg : IsRGood r' n) : IsRGood r n := by
  obtain ⟨ℱ, hanti, hsz, hmult⟩ := hg
  exact ⟨ℱ, hanti, hsz, fun k hk => le_trans hrr (hmult k hk)⟩

/-- Lifting an antichain in `Fin (r + 5)` on `{2, ..., r + 2}` to `Fin n` on `{2, ..., n - 2}`
for `n = 2 * r + 6` or `n = 2 * r + 7`. -/
lemma good_of_bSeq_le (r n : ℕ) (hr : 4 ≤ r) (hn : n = 2 * r + 6 ∨ n = 2 * r + 7)
    (hb : bSeq r 2 ≤ (r + 5).choose 2) : IsRGood r n := by
  classical
  -- Step 1: By dgh_sufficient, obtain an antichain 𝒢 ⊆ Finset (Fin (r + 5)) with r sets on {2, ..., r + 2}.
  let prof : ℕ → ℕ := fun k => if 2 ≤ k ∧ k ≤ r + 2 then r else 0
  have hprof_match : ∀ d, d ≤ r →
      shadowRec (r + 5) prof (r + 2 - d) = bSeq r (r + 2 - d) := by
    have hzero : ∀ s, s ≤ 2 → shadowRec (r + 5) prof (r + 5 - s) = 0 := by
      intro s
      induction s with
      | zero => intro _; rw [Nat.sub_zero, shadowRec_top]; simp [prof]
      | succ s ihs =>
        intro hs
        rw [shadowRec_step (r + 5) prof (by omega), show r + 5 - (s + 1) + 1 = r + 5 - s by omega,
            ihs (by omega), lowerShadow_zero_left]
        simp [prof]; omega
    intro d
    induction d with
    | zero =>
      intro _
      rw [Nat.sub_zero, shadowRec_step (r + 5) prof (by omega)]
      have h1 := hzero 2 le_rfl
      rw [show r + 5 - 2 = r + 2 + 1 by omega] at h1
      rw [h1, lowerShadow_zero_left]
      simp [prof, bSeq, iterShadow]
    | succ d ih =>
      intro hd
      rw [shadowRec_step (r + 5) prof (by omega), bSeq_step r (r + 2 - (d + 1)) (by omega)]
      rw [show r + 2 - (d + 1) + 1 = r + 2 - d by omega, ih (by omega)]
      simp [prof]; omega
  have hprof_bound : ∀ k ≤ r + 5, shadowRec (r + 5) prof k ≤ (r + 5).choose k := by
    have hge2 : ∀ k, 2 ≤ k → k ≤ r + 5 → shadowRec (r + 5) prof k ≤ (r + 5).choose k := by
      intro k hk1 hk2
      rcases le_or_gt k (r + 2) with hle | hgt
      · suffices ¬ (r + 5).choose k < shadowRec (r + 5) prof k by omega
        intro hgt_k
        have hprop : ∀ s, s ≤ k - 2 → (r + 5).choose (k - s) < shadowRec (r + 5) prof (k - s) := by
          intro s
          induction s with
          | zero => intro _; simpa using hgt_k
          | succ s ihs =>
            intro hs
            have hprev := ihs (by omega)
            rw [shadowRec_step (r + 5) prof (by omega), show k - (s + 1) + 1 = k - s by omega]
            have hmono := lowerShadow_mono (k - s) (Nat.le_of_lt hprev)
            rw [lowerShadow_choose (by omega) (by omega), show k - s - 1 = k - (s + 1) by omega] at hmono
            have hpk : prof (k - (s + 1)) = r := by dsimp only [prof]; rw [if_pos (by omega)]
            rw [hpk]; omega
        have hfin := hprop (k - 2) le_rfl
        rw [Nat.sub_sub_self hk1] at hfin
        have h2 := hprof_match r le_rfl
        rw [show r + 2 - r = 2 by omega] at h2
        omega
      · -- k ∈ {r + 3, r + 4, r + 5}: shadowRec is 0!
        have hzero : ∀ s, s ≤ 2 → shadowRec (r + 5) prof (r + 5 - s) = 0 := by
          intro s
          induction s with
          | zero => intro _; rw [Nat.sub_zero, shadowRec_top]; simp [prof]
          | succ s ihs =>
            intro hs
            rw [shadowRec_step (r + 5) prof (by omega), show r + 5 - (s + 1) + 1 = r + 5 - s by omega,
                ihs (by omega), lowerShadow_zero_left]
            simp [prof]; omega
        have h1 := hzero (r + 5 - k) (by omega)
        rw [Nat.sub_sub_self hk2] at h1
        omega
    intro k hk
    rcases le_or_gt 2 k with h2 | hlt2
    · exact hge2 k h2 hk
    · have hdown0 : ∀ s, s ≤ 2 → shadowRec (r + 5) prof (2 - s) ≤ (r + 5).choose (2 - s) := by
        intro s
        induction s with
        | zero => intro _; exact hge2 2 le_rfl (by omega)
        | succ s ihs =>
          intro hs
          have hprev := ihs (by omega)
          rw [shadowRec_step (r + 5) prof (by omega), show 2 - (s + 1) + 1 = 2 - s by omega]
          have hpk : prof (2 - (s + 1)) = 0 := by dsimp only [prof]; rw [if_neg (by omega)]
          rw [hpk, add_zero]
          have hmono := lowerShadow_mono (2 - s) hprev
          rw [lowerShadow_choose (by omega) (by omega), show 2 - s - 1 = 2 - (s + 1) by omega] at hmono
          exact hmono
      have := hdown0 (2 - k) (by omega)
      rwa [Nat.sub_sub_self (by omega)] at this
  obtain ⟨𝒢, hGanti, hGprof⟩ := dgh_sufficient hprof_bound
  -- Step 2: Lift 𝒢 to Fin n!
  let last : Fin n := ⟨n - 1, by omega⟩
  let emb : Fin (r + 5) ↪ Fin n :=
    ⟨fun x => ⟨r + x.val, by omega⟩, fun x y hxy => Fin.ext (by simp at hxy; omega)⟩
  let low2 : Finset (Finset (Fin n)) :=
    (univ : Finset (Fin r)).image (fun x => ({last, ⟨x.val, by omega⟩} : Finset (Fin n)))
  let lowRest : Finset (Finset (Fin n)) :=
    (𝒢.filter (fun A => 2 ≤ A.card ∧ A.card ≤ r + 2)).image (fun A => insert last (A.map emb))
  let lowFam : Finset (Finset (Fin n)) := low2 ∪ lowRest
  let base : Finset (Fin n) := univ.erase last
  let comp (S : Finset (Fin n)) : Finset (Fin n) := base \ (S.erase last)
  -- Upper half: complements of lowFam sets of size ≤ n - (r + 4) (which is r + 2 for 2r+6, r + 3 for 2r+7)!
  let upFam : Finset (Finset (Fin n)) :=
    (lowFam.filter (fun S => S.card ≤ n - (r + 4))).image comp
  let ℱ : Finset (Finset (Fin n)) := lowFam ∪ upFam
  have hlow_last : ∀ S ∈ lowFam, last ∈ S := by
    intro S hS
    rcases mem_union.mp hS with h2 | hR
    · obtain ⟨x, _, rfl⟩ := mem_image.mp h2; simp
    · obtain ⟨A, _, rfl⟩ := mem_image.mp hR; exact mem_insert_self _ _
  have hlow_card_le : ∀ S ∈ lowFam, 2 ≤ S.card ∧ S.card ≤ r + 3 := by
    intro S hS
    rcases mem_union.mp hS with h2 | hR
    · obtain ⟨x, _, rfl⟩ := mem_image.mp h2
      have hne : last ≠ (⟨x.val, by omega⟩ : Fin n) := by
        intro h; have := congrArg Fin.val h; simp [last] at this; omega
      rw [card_pair hne]; omega
    · obtain ⟨A, hA, rfl⟩ := mem_image.mp hR
      have hAc := (mem_filter.mp hA).2
      have hnot : last ∉ A.map emb := by
        intro h; obtain ⟨y, _, hy⟩ := mem_map.mp h
        have heq : r + y.val = n - 1 := congrArg Fin.val hy; omega
      rw [card_insert_of_notMem hnot, card_map]; omega
  have hlow_anti : IsAntichain (· ⊆ ·) (lowFam : Set (Finset (Fin n))) := by
    intro X hX Y hY hne hsub
    simp only [mem_coe, lowFam, mem_union] at hX hY
    rcases hX with hX2 | hXR <;> rcases hY with hY2 | hYR
    · obtain ⟨x, _, rfl⟩ := mem_image.mp hX2
      obtain ⟨y, _, rfl⟩ := mem_image.mp hY2
      have hnx : last ≠ (⟨x.val, by omega⟩ : Fin n) := by
        intro h; have := congrArg Fin.val h; simp [last] at this; omega
      have hny : last ≠ (⟨y.val, by omega⟩ : Fin n) := by
        intro h; have := congrArg Fin.val h; simp [last] at this; omega
      exact hne (eq_of_subset_of_card_le hsub (by rw [card_pair hnx, card_pair hny]))
    · obtain ⟨x, _, rfl⟩ := mem_image.mp hX2
      obtain ⟨A, _, rfl⟩ := mem_image.mp hYR
      have hx : (⟨x.val, by omega⟩ : Fin n) ∈ insert last (A.map emb) := hsub (by simp)
      rcases mem_insert.mp hx with h1 | h2
      · have := congrArg Fin.val h1; simp [last] at this; omega
      · obtain ⟨y, _, hy⟩ := mem_map.mp h2
        have heq : r + y.val = x.val := congrArg Fin.val hy; omega
    · -- X ∈ lowRest (card ≥ 3), Y ∈ low2 (card = 2): impossible!
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hXR
      obtain ⟨y, _, rfl⟩ := mem_image.mp hY2
      have hAc := (mem_filter.mp hA).2
      have hnot : last ∉ A.map emb := by
        intro h; obtain ⟨z, _, hz⟩ := mem_map.mp h
        have heq : r + z.val = n - 1 := congrArg Fin.val hz; omega
      have hny : last ≠ (⟨y.val, by omega⟩ : Fin n) := by
        intro h; have := congrArg Fin.val h; simp [last] at this; omega
      have := card_le_card hsub
      rw [card_insert_of_notMem hnot, card_map, card_pair hny] at this; omega
    · obtain ⟨A, hA, rfl⟩ := mem_image.mp hXR
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hYR
      have hAB : A ⊆ B := by
        intro x hx
        have hmx : emb x ∈ insert last (B.map emb) := hsub (mem_insert_of_mem (mem_map_of_mem emb hx))
        rcases mem_insert.mp hmx with h1 | h2
        · have heq : r + x.val = n - 1 := congrArg Fin.val h1; omega
        · exact (mem_map' emb).mp h2
      have hAB_ne : A ≠ B := fun h => hne (by rw [h])
      exact hGanti (mem_filter.mp hA).1 (mem_filter.mp hB).1 hAB_ne hAB
  have hcomp_not_last : ∀ S, last ∉ comp S := fun S h => (notMem_erase last univ) (mem_sdiff.mp h).1
  have hcomp_card : ∀ S : Finset (Fin n), last ∈ S → (comp S).card = n - S.card := by
    intro S hlast
    have hsub : S.erase last ⊆ base := fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ x⟩
    have hcb : base.card = n - 1 := by
      rw [card_erase_of_mem (mem_univ last), Finset.card_univ, Fintype.card_fin]
    have hce : (S.erase last).card = S.card - 1 := card_erase_of_mem hlast
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨last, hlast⟩
    rw [card_sdiff_of_subset hsub, hcb, hce]; omega
  have hcomp_inj : Set.InjOn comp (lowFam : Set (Finset (Fin n))) := by
    intro A hA B hB hab
    have hAl := hlow_last A hA
    have hBl := hlow_last B hB
    have hsubA : A.erase last ⊆ base := fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ x⟩
    have hsubB : B.erase last ⊆ base := fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ x⟩
    have her : A.erase last = B.erase last := by
      rw [← Finset.sdiff_sdiff_eq_self hsubA, ← Finset.sdiff_sdiff_eq_self hsubB]
      exact congrArg (fun X => base \ X) hab
    rw [← insert_erase hAl, ← insert_erase hBl, her]
  have hup_anti : IsAntichain (· ⊆ ·) (upFam : Set (Finset (Fin n))) := by
    intro X hX Y hY hne hsub
    obtain ⟨A, hA, rfl⟩ := mem_image.mp (mem_coe.mp hX)
    obtain ⟨B, hB, rfl⟩ := mem_image.mp (mem_coe.mp hY)
    have hAl := hlow_last A (mem_filter.mp hA).1
    have hBA : B ⊆ A := by
      intro x hx
      by_cases hxl : x = last
      · exact hxl ▸ hAl
      · exact Classical.byContradiction fun hxA => by
          have hx_cA : x ∈ comp A := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxl, mem_univ x⟩,
            fun h => hxA (mem_erase.mp h).2⟩
          exact (mem_sdiff.mp (hsub hx_cA)).2 (mem_erase.mpr ⟨hxl, hx⟩)
    exact hlow_anti (mem_filter.mp hB).1 (mem_filter.mp hA).1 (fun h => hne (by rw [h])) hBA
  have hℱ_anti : IsAntichain (· ⊆ ·) (ℱ : Set (Finset (Fin n))) := by
    intro X hX Y hY hne hsub
    simp only [mem_coe, ℱ, mem_union] at hX hY
    rcases hX with hXl | hXu <;> rcases hY with hYl | hYu
    · exact hlow_anti hXl hYl hne hsub
    · obtain ⟨B, _, rfl⟩ := mem_image.mp hYu
      exact hcomp_not_last B (hsub (hlow_last X hXl))
    · obtain ⟨A, hA, rfl⟩ := mem_image.mp hXu
      have hAc := (mem_filter.mp hA).2
      have hXc : (comp A).card = n - A.card := hcomp_card A (hlow_last A (mem_filter.mp hA).1)
      have hYc := hlow_card_le Y hYl
      have := card_le_card hsub
      omega
    · exact hup_anti hXu hYu hne hsub
  -- Check multiplicity ≥ r on every k ∈ Icc 2 (n - 2) and image card = Icc 2 (n - 2)!
  have hlow_mult : ∀ k, 2 ≤ k → k ≤ r + 3 → r ≤ (lowFam.filter (fun S => S.card = k)).card := by
    intro k hk1 hk2
    rcases eq_or_lt_of_le hk1 with rfl | hk3
    · have hsub : low2 ⊆ lowFam.filter (fun S => S.card = 2) := by
        intro S hS
        obtain ⟨x, _, rfl⟩ := mem_image.mp hS
        have hnx : last ≠ (⟨x.val, by omega⟩ : Fin n) := by
          intro h; have := congrArg Fin.val h; simp [last] at this; omega
        exact mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem _ (mem_univ x)), card_pair hnx⟩
      have hcard2 : low2.card = r := by
        rw [Finset.card_image_of_injOn, Finset.card_univ, Fintype.card_fin]
        intro x _ y _ hxy
        dsimp only at hxy
        have hmem : (⟨x.val, by omega⟩ : Fin n) ∈ ({last, ⟨y.val, by omega⟩} : Finset (Fin n)) :=
          hxy ▸ (by simp)
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h1 | h2
        · have := congrArg Fin.val h1; simp [last] at this; omega
        · exact Fin.ext (by simpa using congrArg Fin.val h2)
      exact hcard2 ▸ card_le_card hsub
    · let Gk := 𝒢.filter (fun A => A.card = k - 1)
      have hsub : Gk.image (fun A => insert last (A.map emb)) ⊆ lowFam.filter (fun S => S.card = k) := by
        intro S hS
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hS
        obtain ⟨hA𝒢, hAc⟩ := mem_filter.mp hA
        have hnot : last ∉ A.map emb := by
          intro h; obtain ⟨y, _, hy⟩ := mem_map.mp h
          have heq : r + y.val = n - 1 := congrArg Fin.val hy; omega
        refine mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hA𝒢, by omega⟩)), ?_⟩
        rw [card_insert_of_notMem hnot, card_map, hAc]; omega
      have hinj : Set.InjOn (fun A : Finset (Fin (r + 5)) => insert last (A.map emb))
          (Gk : Set (Finset (Fin (r + 5)))) := by
        intro A _ B _ hab
        dsimp only at hab
        ext x
        constructor
        · intro hx
          have hm : emb x ∈ insert last (B.map emb) := hab ▸ mem_insert_of_mem (mem_map_of_mem emb hx)
          rcases mem_insert.mp hm with h1 | h2
          · have heq : r + x.val = n - 1 := congrArg Fin.val h1; omega
          · exact (mem_map' emb).mp h2
        · intro hx
          have hm : emb x ∈ insert last (A.map emb) := hab.symm ▸ mem_insert_of_mem (mem_map_of_mem emb hx)
          rcases mem_insert.mp hm with h1 | h2
          · have heq : r + x.val = n - 1 := congrArg Fin.val h1; omega
          · exact (mem_map' emb).mp h2
      have hGkm : Gk.card = r := by
        have := hGprof (k - 1) (by omega)
        dsimp only [prof] at this
        rwa [if_pos (by omega)] at this
      have hce : (Gk.image (fun A => insert last (A.map emb))).card = r := by
        rw [Finset.card_image_of_injOn hinj, hGkm]
      exact hce ▸ card_le_card hsub
  have hℱ_mult : ∀ k ∈ Icc 2 (n - 2), r ≤ (ℱ.filter (fun S => S.card = k)).card := by
    intro k hk
    have hk' := mem_Icc.mp hk
    rcases le_or_gt k (r + 3) with hlo | hhi
    · have hsub : lowFam.filter (fun S => S.card = k) ⊆ ℱ.filter (fun S => S.card = k) := by
        intro S hS; exact mem_filter.mpr ⟨mem_union_left _ (mem_filter.mp hS).1, (mem_filter.mp hS).2⟩
      exact le_trans (hlow_mult k hk'.1 hlo) (card_le_card hsub)
    · let Lk := lowFam.filter (fun S => S.card = n - k)
      have hsub : Lk.image comp ⊆ ℱ.filter (fun S => S.card = k) := by
        intro X hX
        obtain ⟨S, hS, rfl⟩ := mem_image.mp hX
        obtain ⟨hSl, hSc⟩ := mem_filter.mp hS
        refine mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem comp (mem_filter.mpr ⟨hSl, by omega⟩)), ?_⟩
        rw [hcomp_card S (hlow_last S hSl), hSc]; omega
      have hinj : Set.InjOn comp (Lk : Set (Finset (Fin n))) :=
        hcomp_inj.mono (fun S hS => (mem_filter.mp hS).1)
      have hce : (Lk.image comp).card = Lk.card := Finset.card_image_of_injOn hinj
      exact le_trans (hlow_mult (n - k) (by omega) (by omega)) (hce ▸ card_le_card hsub)
  have hℱ_img : ℱ.image Finset.card = Icc 2 (n - 2) := by
    ext k
    simp only [mem_image, mem_Icc]
    constructor
    · rintro ⟨S, hS, rfl⟩
      rcases mem_union.mp hS with hSl | hSu
      · have := hlow_card_le S hSl; omega
      · obtain ⟨A, hA, rfl⟩ := mem_image.mp hSu
        have hAl := (mem_filter.mp hA).1
        have hAle := (mem_filter.mp hA).2
        have hAc := hlow_card_le A hAl
        rw [hcomp_card A (hlow_last A hAl)]; omega
    · intro hk
      have hpos : 0 < (ℱ.filter (fun S => S.card = k)).card := by
        have := hℱ_mult k (mem_Icc.mpr hk); omega
      obtain ⟨S, hS⟩ := Finset.card_pos.mp hpos
      exact ⟨S, (mem_filter.mp hS).1, (mem_filter.mp hS).2⟩
  refine ⟨ℱ, hℱ_anti, ?_, ?_⟩
  · rw [hℱ_img, Nat.card_Icc]; omega
  · intro k hk; rw [hℱ_img] at hk; exact hℱ_mult k hk

/-- **Proposition 2 (Upper Bound):** For every `r ≥ 4` and every `n ≥ 2 * r + 6`, `IsRGood r n`. -/
theorem good_ge_2r_plus_6 (r n : ℕ) (hr : 4 ≤ r) (hn : 2 * r + 6 ≤ n) : IsRGood r n := by
  let r' := (n - 6) / 2
  have hrr' : r ≤ r' := by omega
  have hr'4 : 4 ≤ r' := by omega
  have hpar : n = 2 * r' + 6 ∨ n = 2 * r' + 7 := by omega
  exact isRGood_mono_r hrr' (good_of_bSeq_le r' n hr'4 hpar (bSeq_two_le r' hr'4))

end Erdos776
