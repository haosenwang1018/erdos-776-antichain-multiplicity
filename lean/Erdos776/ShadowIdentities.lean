module

public import Erdos776.Cascade

@[expose] public section

open Nat

namespace Erdos776

/-! ## Pure `ℕ` shadow-sequence identities for Lemmas 2 and 3 -/

lemma lowerShadow_small {m k : ℕ} (hm : m ≤ k) :
    lowerShadow (m + 1) (k + 1) = (k + 1) + lowerShadow m k := by
  have h1 : (k + 1).choose (k + 1) = 1 := Nat.choose_self (k + 1)
  have h2 : m < (k + 1).choose k := by
    rw [Nat.choose_succ_self_right]; omega
  have h := lowerShadow_add_choose (a := k + 1) (k := k + 1) (r := m)
    (by omega) (by omega) (by simpa using h2)
  rw [h1, Nat.add_sub_cancel, Nat.choose_succ_self_right] at h
  simpa [Nat.add_comm] using h

lemma lowerShadow_small_closed {m k : ℕ} (hm : m ≤ k) :
    2 * lowerShadow m k = m * (2 * k + 1 - m) := by
  induction m generalizing k with
  | zero => simp [lowerShadow_zero_left]
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k' =>
      rw [lowerShadow_small (by omega)]
      have hih := ih (k := k') (by omega)
      zify [show m ≤ 2 * k' + 1 by omega, show m + 1 ≤ 2 * (k' + 1) + 1 by omega] at hih ⊢
      nlinarith

lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  obtain ⟨t, ht⟩ := Nat.even_mul_pred_self n
  omega

lemma six_mul_choose_three (n : ℕ) : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  have h1 := Nat.choose_succ_right_eq n 2
  have h2 := two_mul_choose_two n
  have h3 : 2 + 1 = 3 := rfl
  rw [h3] at h1
  nlinarith

lemma choose_add_one_eq (a k : ℕ) (hk : 1 ≤ k) :
    (a + 1).choose k = a.choose (k - 1) + a.choose k := by
  have h : k = (k - 1) + 1 := by omega
  conv_lhs => rw [h, choose_add_one_add_one]
  rw [← h]

/-- Downward shadow sequence with constant `+ r` at each step:
`iterShadow r start steps` applies `x ↦ lowerShadow x k + r` `steps` times starting from `x = r` at level `k = start`. -/
def iterShadow (r start : ℕ) : ℕ → ℕ
  | 0 => r
  | steps + 1 => lowerShadow (iterShadow r start steps) (start - steps) + r

def aSeq (r j : ℕ) : ℕ := iterShadow r (r + 1) (r + 1 - j)
def bSeq (r j : ℕ) : ℕ := iterShadow r (r + 2) (r + 2 - j)

lemma aSeq_step (r j : ℕ) (hj : j ≤ r) :
    aSeq r j = lowerShadow (aSeq r (j + 1)) (j + 1) + r := by
  unfold aSeq
  have h1 : r + 1 - j = (r + 1 - (j + 1)) + 1 := by omega
  have h2 : r + 1 - (r + 1 - (j + 1)) = j + 1 := by omega
  rw [h1, iterShadow, h2]

lemma bSeq_step (r j : ℕ) (hj : j ≤ r + 1) :
    bSeq r j = lowerShadow (bSeq r (j + 1)) (j + 1) + r := by
  unfold bSeq
  have h1 : r + 2 - j = (r + 2 - (j + 1)) + 1 := by omega
  have h2 : r + 2 - (r + 2 - (j + 1)) = j + 1 := by omega
  rw [h1, iterShadow, h2]

/-! ### Helper: `lowerShadow` of a 6-term cascade -/

lemma lowerShadow_cascade6 {a₁ a₂ a₃ a₄ a₅ a₆ k : ℕ}
    (hk : 6 ≤ k) (h6 : k - 5 ≤ a₆) (h56 : a₆ < a₅) (h45 : a₅ < a₄)
    (h34 : a₄ < a₃) (h23 : a₃ < a₂) (h12 : a₂ < a₁) :
    lowerShadow (a₁.choose k + a₂.choose (k - 1) + a₃.choose (k - 2) +
                 a₄.choose (k - 3) + a₅.choose (k - 4) + a₆.choose (k - 5)) k =
    a₁.choose (k - 1) + a₂.choose (k - 2) + a₃.choose (k - 3) +
    a₄.choose (k - 4) + a₅.choose (k - 5) + a₆.choose (k - 6) := by
  have step_lt : ∀ x y j, x < y → 1 ≤ j → j ≤ x + 1 → x.choose j < y.choose j := by
    intro x y j hxy hj hx
    have h1 := choose_add_one_eq x j hj
    have h2 : (x + 1).choose j ≤ y.choose j := Nat.choose_le_choose j hxy
    have hpos : 1 ≤ x.choose (j - 1) := Nat.choose_pos (by omega)
    omega
  have t5 : a₆.choose (k - 5) < a₅.choose (k - 5) := step_lt _ _ _ h56 (by omega) (by omega)
  have t4 : a₅.choose (k - 4) + a₆.choose (k - 5) < a₄.choose (k - 4) := by
    have h1 := choose_add_one_eq a₅ (k - 4) (by omega)
    have h2 : (a₅ + 1).choose (k - 4) ≤ a₄.choose (k - 4) := Nat.choose_le_choose _ h45
    have hsub : k - 4 - 1 = k - 5 := by omega
    rw [hsub] at h1; omega
  have t3 : a₄.choose (k - 3) + (a₅.choose (k - 4) + a₆.choose (k - 5)) < a₃.choose (k - 3) := by
    have h1 := choose_add_one_eq a₄ (k - 3) (by omega)
    have h2 : (a₄ + 1).choose (k - 3) ≤ a₃.choose (k - 3) := Nat.choose_le_choose _ h34
    have hsub : k - 3 - 1 = k - 4 := by omega
    rw [hsub] at h1; omega
  have t2 : a₃.choose (k - 2) + (a₄.choose (k - 3) + (a₅.choose (k - 4) + a₆.choose (k - 5))) <
      a₂.choose (k - 2) := by
    have h1 := choose_add_one_eq a₃ (k - 2) (by omega)
    have h2 : (a₃ + 1).choose (k - 2) ≤ a₂.choose (k - 2) := Nat.choose_le_choose _ h23
    have hsub : k - 2 - 1 = k - 3 := by omega
    rw [hsub] at h1; omega
  have t1 : a₂.choose (k - 1) + (a₃.choose (k - 2) + (a₄.choose (k - 3) +
      (a₅.choose (k - 4) + a₆.choose (k - 5)))) < a₁.choose (k - 1) := by
    have h1 := choose_add_one_eq a₂ (k - 1) (by omega)
    have h2 : (a₂ + 1).choose (k - 1) ≤ a₁.choose (k - 1) := Nat.choose_le_choose _ h12
    have hsub : k - 1 - 1 = k - 2 := by omega
    rw [hsub] at h1; omega
  have hassoc :
      a₁.choose k + a₂.choose (k - 1) + a₃.choose (k - 2) +
      a₄.choose (k - 3) + a₅.choose (k - 4) + a₆.choose (k - 5) =
      a₁.choose k + (a₂.choose (k - 1) + (a₃.choose (k - 2) +
      (a₄.choose (k - 3) + (a₅.choose (k - 4) + a₆.choose (k - 5))))) := by omega
  rw [hassoc]
  rw [lowerShadow_add_choose (by omega) (by omega) t1]
  rw [lowerShadow_add_choose (by omega) (by omega) (by simpa [show k - 1 - 1 = k - 2 by omega] using t2)]
  rw [show k - 1 - 1 = k - 2 by omega]
  rw [lowerShadow_add_choose (by omega) (by omega) (by simpa [show k - 2 - 1 = k - 3 by omega] using t3)]
  rw [show k - 2 - 1 = k - 3 by omega]
  rw [lowerShadow_add_choose (by omega) (by omega) (by simpa [show k - 3 - 1 = k - 4 by omega] using t4)]
  rw [show k - 3 - 1 = k - 4 by omega]
  rw [lowerShadow_add_choose (by omega) (by omega) (by simpa [show k - 4 - 1 = k - 5 by omega] using t5)]
  rw [show k - 4 - 1 = k - 5 by omega]
  rw [lowerShadow_choose (by omega) (by omega)]
  rw [show k - 5 - 1 = k - 6 by omega]
  omega

lemma lowerShadow_cascade5 {a₁ a₂ a₃ a₄ a₅ k : ℕ}
    (hk : 5 ≤ k) (h5 : k - 4 ≤ a₅) (h45 : a₅ < a₄)
    (h34 : a₄ < a₃) (h23 : a₃ < a₂) (h12 : a₂ < a₁) :
    lowerShadow (a₁.choose k + a₂.choose (k - 1) + a₃.choose (k - 2) +
                 a₄.choose (k - 3) + a₅.choose (k - 4)) k =
    a₁.choose (k - 1) + a₂.choose (k - 2) + a₃.choose (k - 3) +
    a₄.choose (k - 4) + a₅.choose (k - 5) := by
  have t4 : a₅.choose (k - 4) < a₄.choose (k - 4) := by
    have h1 := choose_add_one_eq a₅ (k - 4) (by omega)
    have h2 : (a₅ + 1).choose (k - 4) ≤ a₄.choose (k - 4) := Nat.choose_le_choose _ h45
    have hpos : 1 ≤ a₅.choose (k - 4 - 1) := Nat.choose_pos (by omega)
    omega
  have t3 : a₄.choose (k - 3) + a₅.choose (k - 4) < a₃.choose (k - 3) := by
    have h1 := choose_add_one_eq a₄ (k - 3) (by omega)
    have h2 : (a₄ + 1).choose (k - 3) ≤ a₃.choose (k - 3) := Nat.choose_le_choose _ h34
    rw [show k - 3 - 1 = k - 4 by omega] at h1; omega
  have t2 : a₃.choose (k - 2) + (a₄.choose (k - 3) + a₅.choose (k - 4)) < a₂.choose (k - 2) := by
    have h1 := choose_add_one_eq a₃ (k - 2) (by omega)
    have h2 : (a₃ + 1).choose (k - 2) ≤ a₂.choose (k - 2) := Nat.choose_le_choose _ h23
    rw [show k - 2 - 1 = k - 3 by omega] at h1; omega
  have t1 : a₂.choose (k - 1) + (a₃.choose (k - 2) + (a₄.choose (k - 3) + a₅.choose (k - 4))) <
      a₁.choose (k - 1) := by
    have h1 := choose_add_one_eq a₂ (k - 1) (by omega)
    have h2 : (a₂ + 1).choose (k - 1) ≤ a₁.choose (k - 1) := Nat.choose_le_choose _ h12
    rw [show k - 1 - 1 = k - 2 by omega] at h1; omega
  have hassoc :
      a₁.choose k + a₂.choose (k - 1) + a₃.choose (k - 2) + a₄.choose (k - 3) + a₅.choose (k - 4) =
      a₁.choose k + (a₂.choose (k - 1) + (a₃.choose (k - 2) + (a₄.choose (k - 3) + a₅.choose (k - 4)))) := by omega
  rw [hassoc]
  rw [lowerShadow_add_choose (by omega) (by omega) t1]
  rw [lowerShadow_add_choose (by omega) (by omega) (by simpa [show k - 1 - 1 = k - 2 by omega] using t2)]
  rw [show k - 1 - 1 = k - 2 by omega]
  rw [lowerShadow_add_choose (by omega) (by omega) (by simpa [show k - 2 - 1 = k - 3 by omega] using t3)]
  rw [show k - 2 - 1 = k - 3 by omega]
  rw [lowerShadow_add_choose (by omega) (by omega) (by simpa [show k - 3 - 1 = k - 4 by omega] using t4)]
  rw [show k - 3 - 1 = k - 4 by omega]
  rw [lowerShadow_choose (by omega) (by omega)]
  rw [show k - 4 - 1 = k - 5 by omega]
  omega

lemma lowerShadow_cascade4 {a₁ a₂ a₃ a₄ k : ℕ}
    (hk : 4 ≤ k) (h4 : k - 3 ≤ a₄) (h34 : a₄ < a₃) (h23 : a₃ < a₂) (h12 : a₂ < a₁) :
    lowerShadow (a₁.choose k + a₂.choose (k - 1) + a₃.choose (k - 2) + a₄.choose (k - 3)) k =
    a₁.choose (k - 1) + a₂.choose (k - 2) + a₃.choose (k - 3) + a₄.choose (k - 4) := by
  have t3 : a₄.choose (k - 3) < a₃.choose (k - 3) := by
    have h1 := choose_add_one_eq a₄ (k - 3) (by omega)
    have h2 : (a₄ + 1).choose (k - 3) ≤ a₃.choose (k - 3) := Nat.choose_le_choose _ h34
    have hpos : 1 ≤ a₄.choose (k - 3 - 1) := Nat.choose_pos (by omega)
    omega
  have t2 : a₃.choose (k - 2) + a₄.choose (k - 3) < a₂.choose (k - 2) := by
    have h1 := choose_add_one_eq a₃ (k - 2) (by omega)
    have h2 : (a₃ + 1).choose (k - 2) ≤ a₂.choose (k - 2) := Nat.choose_le_choose _ h23
    rw [show k - 2 - 1 = k - 3 by omega] at h1; omega
  have t1 : a₂.choose (k - 1) + (a₃.choose (k - 2) + a₄.choose (k - 3)) < a₁.choose (k - 1) := by
    have h1 := choose_add_one_eq a₂ (k - 1) (by omega)
    have h2 : (a₂ + 1).choose (k - 1) ≤ a₁.choose (k - 1) := Nat.choose_le_choose _ h12
    rw [show k - 1 - 1 = k - 2 by omega] at h1; omega
  have hassoc :
      a₁.choose k + a₂.choose (k - 1) + a₃.choose (k - 2) + a₄.choose (k - 3) =
      a₁.choose k + (a₂.choose (k - 1) + (a₃.choose (k - 2) + a₄.choose (k - 3))) := by omega
  rw [hassoc]
  rw [lowerShadow_add_choose (by omega) (by omega) t1]
  rw [lowerShadow_add_choose (by omega) (by omega) (by simpa [show k - 1 - 1 = k - 2 by omega] using t2)]
  rw [show k - 1 - 1 = k - 2 by omega]
  rw [lowerShadow_add_choose (by omega) (by omega) (by simpa [show k - 2 - 1 = k - 3 by omega] using t3)]
  rw [show k - 2 - 1 = k - 3 by omega]
  rw [lowerShadow_choose (by omega) (by omega)]
  rw [show k - 3 - 1 = k - 4 by omega]
  omega

lemma lowerShadow_cascade3 {a₁ a₂ a₃ k : ℕ}
    (hk : 3 ≤ k) (h3 : k - 2 ≤ a₃) (h23 : a₃ < a₂) (h12 : a₂ < a₁) :
    lowerShadow (a₁.choose k + a₂.choose (k - 1) + a₃.choose (k - 2)) k =
    a₁.choose (k - 1) + a₂.choose (k - 2) + a₃.choose (k - 3) := by
  have t2 : a₃.choose (k - 2) < a₂.choose (k - 2) := by
    have h1 := choose_add_one_eq a₃ (k - 2) (by omega)
    have h2 : (a₃ + 1).choose (k - 2) ≤ a₂.choose (k - 2) := Nat.choose_le_choose _ h23
    have hpos : 1 ≤ a₃.choose (k - 2 - 1) := Nat.choose_pos (by omega)
    omega
  have t1 : a₂.choose (k - 1) + a₃.choose (k - 2) < a₁.choose (k - 1) := by
    have h1 := choose_add_one_eq a₂ (k - 1) (by omega)
    have h2 : (a₂ + 1).choose (k - 1) ≤ a₁.choose (k - 1) := Nat.choose_le_choose _ h12
    rw [show k - 1 - 1 = k - 2 by omega] at h1; omega
  rw [add_assoc]
  rw [lowerShadow_add_choose (by omega) (by omega) t1]
  rw [lowerShadow_add_choose (by omega) (by omega) (by simpa [show k - 1 - 1 = k - 2 by omega] using t2)]
  rw [show k - 1 - 1 = k - 2 by omega]
  rw [lowerShadow_choose (by omega) (by omega)]
  rw [show k - 2 - 1 = k - 3 by omega]
  omega

lemma lowerShadow_cascade2 {a₁ a₂ k : ℕ}
    (hk : 2 ≤ k) (h2 : k - 1 ≤ a₂) (h12 : a₂ < a₁) :
    lowerShadow (a₁.choose k + a₂.choose (k - 1)) k =
    a₁.choose (k - 1) + a₂.choose (k - 2) := by
  have t1 : a₂.choose (k - 1) < a₁.choose (k - 1) := by
    have h1 := choose_add_one_eq a₂ (k - 1) (by omega)
    have h2 : (a₂ + 1).choose (k - 1) ≤ a₁.choose (k - 1) := Nat.choose_le_choose _ h12
    have hpos : 1 ≤ a₂.choose (k - 1 - 1) := Nat.choose_pos (by omega)
    omega
  rw [lowerShadow_add_choose (by omega) (by omega) t1]
  rw [lowerShadow_choose (by omega) (by omega)]
  rw [show k - 1 - 1 = k - 2 by omega]

/-! ### Lemma 2: `aSeq r 1 ≥ 2 * r + 5` for all `r ≥ 11` -/

lemma aSeq_r_eq (r : ℕ) (hr : 6 ≤ r) :
    aSeq r r = (r + 2).choose r + (r - 1) := by
  have ha_top : aSeq r (r + 1) = r := by simp [aSeq, iterShadow]
  rw [aSeq_step r r (by omega), ha_top]
  have hsm := lowerShadow_small_closed (m := r) (k := r + 1) (by omega)
  have hch := two_mul_choose_two (r + 2)
  have hsym : (r + 2).choose r = (r + 2).choose 2 := by
    rw [← Nat.choose_symm (by omega : r ≤ r + 2)]; congr 1; omega
  rw [hsym]
  zify [show r ≤ 2 * (r + 1) + 1 by omega, show 1 ≤ r by omega, show 1 ≤ r + 2 by omega] at hsm hch ⊢
  nlinarith

lemma aSeq_rm1_eq (r : ℕ) (hr : 6 ≤ r) :
    aSeq r (r - 1) =
      (r + 2).choose (r - 1) + r.choose (r - 2) + (r - 2).choose (r - 3) +
      (r - 4).choose (r - 4) + (r - 5).choose (r - 5) := by
  rw [aSeq_step r (r - 1) (by omega), show r - 1 + 1 = r by omega, aSeq_r_eq r hr]
  have hrem_lt : r - 1 < (r + 2).choose (r - 1) := by
    have hsym : (r + 2).choose (r - 1) = (r + 2).choose 3 := by
      rw [← Nat.choose_symm (by omega : r - 1 ≤ r + 2)]; congr 1; omega
    rw [hsym]
    have h6 := six_mul_choose_three (r + 2)
    zify [show 1 ≤ r by omega, show 1 ≤ r + 2 by omega, show 2 ≤ r + 2 by omega] at h6 ⊢
    nlinarith [sq_nonneg ((r : ℤ) - 6)]
  rw [lowerShadow_add_choose (by omega) (by omega) hrem_lt]
  have hsm := lowerShadow_small_closed (m := r - 1) (k := r - 1) (by omega)
  have hch := two_mul_choose_two r
  have hsym1 : r.choose (r - 2) = r.choose 2 := by
    rw [← Nat.choose_symm (by omega : r - 2 ≤ r)]; congr 1; omega
  have hsym2 : (r - 2).choose (r - 3) = r - 2 := by
    rw [← Nat.choose_symm (by omega : r - 3 ≤ r - 2), show r - 2 - (r - 3) = 1 by omega, Nat.choose_one_right]
  rw [hsym1, hsym2, Nat.choose_self, Nat.choose_self]
  zify [show r - 1 ≤ 2 * (r - 1) + 1 by omega, show 1 ≤ r by omega, show 2 ≤ r by omega] at hsm hch ⊢
  nlinarith

lemma aSeq_rm2_ge (r : ℕ) (hr : 10 ≤ r) :
    (r + 2).choose (r - 2) + r.choose (r - 3) + (r - 2).choose (r - 4) +
    (r - 4).choose (r - 5) + (r - 5).choose (r - 6) + (r - 6).choose (r - 7) ≤ aSeq r (r - 2) := by
  rw [aSeq_step r (r - 2) (by omega), show r - 2 + 1 = r - 1 by omega, aSeq_rm1_eq r (by omega)]
  have hsh := lowerShadow_cascade5 (a₁ := r + 2) (a₂ := r) (a₃ := r - 2) (a₄ := r - 4) (a₅ := r - 5)
    (k := r - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hsub : r - 1 - 1 = r - 2 ∧ r - 1 - 2 = r - 3 ∧ r - 1 - 3 = r - 4 ∧
      r - 1 - 4 = r - 5 ∧ r - 1 - 5 = r - 6 := by omega
  simp only [hsub.1, hsub.2.1, hsub.2.2.1, hsub.2.2.2.1, hsub.2.2.2.2] at hsh
  rw [hsh]
  have h6 : (r - 6).choose (r - 7) = r - 6 := by
    rw [← Nat.choose_symm (by omega : r - 7 ≤ r - 6), show r - 6 - (r - 7) = 1 by omega, Nat.choose_one_right]
  rw [h6]; omega

lemma aSeq_six_ge (r : ℕ) (hr : 23 ≤ r) :
    (r + 2).choose 6 + r.choose 5 + (r - 2).choose 4 + (r - 4).choose 3 +
    (r - 5).choose 2 + (r - 6).choose 1 + r ≤ aSeq r 6 := by
  have hprop : ∀ d, d ≤ r - 9 →
      let j := r - 2 - d
      (r + 2).choose j + r.choose (j - 1) + (r - 2).choose (j - 2) +
      (r - 4).choose (j - 3) + (r - 5).choose (j - 4) + (r - 6).choose (j - 5) ≤ aSeq r j := by
    intro d
    induction d with
    | zero => intro _; simpa only [Nat.sub_zero, Nat.sub_sub] using aSeq_rm2_ge r (by omega)
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      set j := r - 2 - (d + 1)
      have hj1 : j + 1 = r - 2 - d := by omega
      dsimp only
      rw [aSeq_step r j (by omega)]
      have hmono := lowerShadow_mono (j + 1) (by simpa [hj1] using hprev)
      have hsh := lowerShadow_cascade6 (a₁ := r + 2) (a₂ := r) (a₃ := r - 2) (a₄ := r - 4)
        (a₅ := r - 5) (a₆ := r - 6) (k := j + 1) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      have hsub : r - 2 - d - 1 = j ∧ r - 2 - d - 2 = j - 1 ∧ r - 2 - d - 3 = j - 2 ∧
          r - 2 - d - 4 = j - 3 ∧ r - 2 - d - 5 = j - 4 ∧
          j + 1 - 1 = j ∧ j + 1 - 2 = j - 1 ∧ j + 1 - 3 = j - 2 ∧
          j + 1 - 4 = j - 3 ∧ j + 1 - 5 = j - 4 ∧ j + 1 - 6 = j - 5 := by omega
      simp only [hsub.1, hsub.2.1, hsub.2.2.1, hsub.2.2.2.1, hsub.2.2.2.2.1] at hmono
      rw [← hj1] at hmono
      simp only [hsub.2.2.2.2.2.1, hsub.2.2.2.2.2.2.1, hsub.2.2.2.2.2.2.2.1,
                 hsub.2.2.2.2.2.2.2.2.1, hsub.2.2.2.2.2.2.2.2.2.1, hsub.2.2.2.2.2.2.2.2.2.2] at hsh
      rw [hsh] at hmono
      omega
  have ha7 := hprop (r - 9) le_rfl
  simp only [show r - 2 - (r - 9) = 7 by omega] at ha7
  rw [aSeq_step r 6 (by omega)]
  have hmono := lowerShadow_mono 7 ha7
  have hsh := lowerShadow_cascade6 (a₁ := r + 2) (a₂ := r) (a₃ := r - 2) (a₄ := r - 4)
    (a₅ := r - 5) (a₆ := r - 6) (k := 7) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  norm_num at hsh hmono
  rw [hsh] at hmono
  simp only [Nat.reduceAdd, Nat.choose_one_right] at hmono ⊢
  omega

/-- **Lemma 2 (Asymptotic):** `aSeq r 1 ≥ 2 * r + 5` for all `r ≥ 23`. -/
lemma aSeq_one_ge_of_ge23 (r : ℕ) (hr : 23 ≤ r) : 2 * r + 5 ≤ aSeq r 1 := by
  have hc72 : Nat.choose 7 2 = 21 := by decide
  have hc52 : Nat.choose 5 2 = 10 := by decide
  have hc42 : Nat.choose 4 2 = 6 := by decide
  have hc32 : Nat.choose 3 2 = 3 := by decide
  have hc11 : Nat.choose 1 1 = 1 := by decide
  -- j = 6
  have h6 : (r + 2).choose 6 + r.choose 5 + (r - 2).choose 4 + (r - 3).choose 3 +
      Nat.choose 7 2 + Nat.choose 1 1 ≤ aSeq r 6 := by
    have h6raw := aSeq_six_ge r hr
    have hp1 : (r - 4).choose 2 = (r - 5).choose 1 + (r - 5).choose 2 := by
      have := choose_add_one_eq (r - 5) 2 (by omega)
      rwa [show r - 5 + 1 = r - 4 by omega] at this
    have hp2 : (r - 3).choose 3 = (r - 4).choose 2 + (r - 4).choose 3 := by
      have := choose_add_one_eq (r - 4) 3 (by omega)
      rwa [show r - 4 + 1 = r - 3 by omega] at this
    simp only [Nat.choose_one_right, hc72, hc11] at h6raw hp1 ⊢
    omega
  -- j = 5
  have h5 : (r + 2).choose 5 + r.choose 4 + (r - 1).choose 3 +
      Nat.choose 5 2 + Nat.choose 1 1 ≤ aSeq r 5 := by
    rw [aSeq_step r 5 (by omega)]
    have hm := lowerShadow_mono 6 h6
    have hsh := lowerShadow_cascade6 (a₁ := r + 2) (a₂ := r) (a₃ := r - 2) (a₄ := r - 3)
      (a₅ := 7) (a₆ := 1) (k := 6) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    norm_num at hsh hm
    rw [hsh] at hm
    have hp1 : (r - 2).choose 2 = (r - 3).choose 1 + (r - 3).choose 2 := by
      have := choose_add_one_eq (r - 3) 2 (by omega)
      rwa [show r - 3 + 1 = r - 2 by omega] at this
    have hp2 : (r - 1).choose 3 = (r - 2).choose 2 + (r - 2).choose 3 := by
      have := choose_add_one_eq (r - 2) 3 (by omega)
      rwa [show r - 2 + 1 = r - 1 by omega] at this
    simp only [Nat.reduceAdd, Nat.choose_one_right, Nat.choose_zero_right, hc52, hc11] at hp1 hm ⊢
    omega
  -- j = 4
  have h4 : (r + 2).choose 4 + (r + 1).choose 3 + Nat.choose 4 2 + Nat.choose 1 1 ≤ aSeq r 4 := by
    rw [aSeq_step r 4 (by omega)]
    have hm := lowerShadow_mono 5 h5
    have hsh := lowerShadow_cascade5 (a₁ := r + 2) (a₂ := r) (a₃ := r - 1) (a₄ := 5) (a₅ := 1)
      (k := 5) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    norm_num at hsh hm
    rw [hsh] at hm
    have hp1 : r.choose 2 = (r - 1).choose 1 + (r - 1).choose 2 := by
      have := choose_add_one_eq (r - 1) 2 (by omega)
      rwa [show r - 1 + 1 = r by omega] at this
    have hp2 : (r + 1).choose 3 = r.choose 2 + r.choose 3 := choose_add_one_eq r 3 (by omega)
    simp only [Nat.reduceAdd, Nat.choose_one_right, Nat.choose_zero_right, hc42, hc11] at hp1 hm ⊢
    omega
  -- j = 3
  have h3 : (r + 3).choose 3 + Nat.choose 3 2 + Nat.choose 1 1 ≤ aSeq r 3 := by
    rw [aSeq_step r 3 (by omega)]
    have hm := lowerShadow_mono 4 h4
    have hsh := lowerShadow_cascade4 (a₁ := r + 2) (a₂ := r + 1) (a₃ := 4) (a₄ := 1)
      (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega)
    norm_num at hsh hm
    rw [hsh] at hm
    have hp1 : (r + 2).choose 2 = (r + 1).choose 1 + (r + 1).choose 2 :=
      choose_add_one_eq (r + 1) 2 (by omega)
    have hp2 : (r + 3).choose 3 = (r + 2).choose 2 + (r + 2).choose 3 :=
      choose_add_one_eq (r + 2) 3 (by omega)
    simp only [Nat.reduceAdd, Nat.choose_one_right, Nat.choose_zero_right, hc32, hc11] at hp1 hm ⊢
    omega
  -- j = 2
  have h2 : (r + 4).choose 2 + Nat.choose 1 1 ≤ aSeq r 2 := by
    rw [aSeq_step r 2 (by omega)]
    have hm := lowerShadow_mono 3 h3
    have hsh := lowerShadow_cascade3 (a₁ := r + 3) (a₂ := 3) (a₃ := 1)
      (k := 3) (by omega) (by omega) (by omega) (by omega)
    norm_num at hsh hm
    rw [hsh] at hm
    have hp1 : (r + 4).choose 2 = (r + 3).choose 1 + (r + 3).choose 2 :=
      choose_add_one_eq (r + 3) 2 (by omega)
    simp only [Nat.reduceAdd, Nat.choose_one_right, Nat.choose_zero_right, hc11] at hp1 hm ⊢
    omega
  -- j = 1
  rw [aSeq_step r 1 (by omega)]
  have hm := lowerShadow_mono 2 h2
  have hsh := lowerShadow_cascade2 (a₁ := r + 4) (a₂ := 1) (k := 2) (by omega) (by omega) (by omega)
  rw [hsh] at hm
  simp only [Nat.reduceSub, Nat.reduceAdd, Nat.choose_one_right, Nat.choose_zero_right] at hm ⊢
  omega

/-- Fast upward search for `maxChoose` (starts from `k`, steps by 1 — takes ≤ 60 steps for `r ≤ 30`!). -/
def maxChooseUp (m k : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | fuel + 1, a => if (a + 1).choose k ≤ m then maxChooseUp m k fuel (a + 1) else a

lemma maxChooseUp_spec {m k fuel a : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hle : a.choose k ≤ m) (hhi : m < (a + fuel + 1).choose k) :
    maxChooseUp m k fuel a = maxChoose m k := by
  induction fuel generalizing a with
  | zero =>
    exact (maxChoose_spec hk hm hle (by simpa using hhi)).symm
  | succ fuel ih =>
    unfold maxChooseUp
    split_ifs with h
    · exact ih h (by rwa [show a + 1 + fuel + 1 = a + (fuel + 1) + 1 by omega])
    · exact (maxChoose_spec hk hm hle (by omega)).symm

/-- Fast computable `lowerShadow` with explicit upper bound `B` on top index (`a ≤ B`). -/
def lowerShadowFast (B : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | 0, _ + 1 => 0
  | m + 1, k + 1 =>
    let a := maxChooseUp (m + 1) (k + 1) B 0
    a.choose k + lowerShadowFast B (m + 1 - a.choose (k + 1)) k

lemma lowerShadowFast_eq (B m k : ℕ) (hB : m < (B + 1).choose k) :
    lowerShadowFast B m k = lowerShadow m k := by
  induction k generalizing m with
  | zero =>
    cases m <;> rfl
  | succ k' ih =>
    cases m with
    | zero => rfl
    | succ m' =>
      unfold lowerShadowFast lowerShadow
      dsimp only
      have h0 : (0 : ℕ).choose (k' + 1) ≤ m' + 1 := by simp
      have hmc : maxChooseUp (m' + 1) (k' + 1) B 0 = maxChoose (m' + 1) (k' + 1) :=
        maxChooseUp_spec (by omega) (by omega) h0 (by simpa using hB)
      rw [hmc]
      set a := maxChoose (m' + 1) (k' + 1)
      have ha_lt : m' + 1 < (a + 1).choose (k' + 1) := choose_succ_gt_of_maxChoose (by omega) (by omega)
      have ha_le_m : a.choose (k' + 1) ≤ m' + 1 := choose_maxChoose_le (m' + 1) (k' + 1) (by omega)
      have ha_le : a ≤ B := by
        by_contra hgt
        push_neg at hgt
        have h2 := Nat.choose_le_choose (k' + 1) (show B + 1 ≤ a by omega)
        omega
      have hrem : m' + 1 - a.choose (k' + 1) < (B + 1).choose k' := by
        rw [choose_add_one_add_one] at ha_lt
        have h2 : a.choose k' ≤ (B + 1).choose k' := Nat.choose_le_choose k' (by omega)
        omega
      rw [ih (m' + 1 - a.choose (k' + 1)) hrem]

def iterShadowFast (B r start : ℕ) : ℕ → ℕ
  | 0 => r
  | steps + 1 => lowerShadowFast B (iterShadowFast B r start steps) (start - steps) + r

/-- If `iterShadowFast B r start steps < (B + 1).choose (start - steps)` at every step,
then `iterShadowFast B r start steps = iterShadow r start steps`. -/
def iterShadowFastCheck (B r start : ℕ) : ℕ → Bool
  | 0 => true
  | steps + 1 =>
    iterShadowFastCheck B r start steps &&
    decide (iterShadowFast B r start steps < (B + 1).choose (start - steps))

lemma iterShadowFast_eq {B r start steps : ℕ}
    (hchk : iterShadowFastCheck B r start steps = true) :
    iterShadowFast B r start steps = iterShadow r start steps := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    unfold iterShadowFastCheck at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    unfold iterShadowFast iterShadow
    rw [lowerShadowFast_eq B _ _ hchk.2, ih hchk.1]

/-- **Lemma 2 (Complete):** `aSeq r 1 ≥ 2 * r + 5` for ALL `r ≥ 11`. -/
theorem aSeq_one_ge (r : ℕ) (hr : 11 ≤ r) : 2 * r + 5 ≤ aSeq r 1 := by
  by_cases h23 : 23 ≤ r
  · exact aSeq_one_ge_of_ge23 r h23
  · interval_cases r
    all_goals
      unfold aSeq
      rw [← iterShadowFast_eq (B := 50) (by decide)]
      decide

end Erdos776
