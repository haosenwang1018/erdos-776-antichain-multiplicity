module

public import Mathlib.Combinatorics.SetFamily.KruskalKatona
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic

@[expose] public section

open Finset Nat
open scoped FinsetFamily

namespace Erdos776

/-! ## 1. Cascade representation and Kruskal–Katona lower shadow on `ℕ` -/

/-- Find the largest `a ≤ b` such that `a.choose k ≤ m`. -/
def maxChooseAux (m k : ℕ) : ℕ → ℕ
  | 0 => 0
  | a + 1 => if (a + 1).choose k ≤ m then a + 1 else maxChooseAux m k a

def maxChoose (m k : ℕ) : ℕ := maxChooseAux m k (m + k)

/-- Exact Kruskal–Katona lower shadow of `m` sets of size `k` (maps level `k` to `k - 1`). -/
def lowerShadow : ℕ → ℕ → ℕ
  | _, 0 => 0
  | 0, _ + 1 => 0
  | m + 1, k + 1 =>
    let a := maxChoose (m + 1) (k + 1)
    a.choose k + lowerShadow (m + 1 - a.choose (k + 1)) k

lemma choose_add_one_add_one (a k : ℕ) :
    (a + 1).choose (k + 1) = a.choose k + a.choose (k + 1) :=
  Nat.choose_succ_succ a k

lemma maxChooseAux_le (m k b : ℕ) : maxChooseAux m k b ≤ b := by
  induction b with
  | zero => simp [maxChooseAux]
  | succ b ih =>
    unfold maxChooseAux
    split_ifs
    · exact le_rfl
    · exact ih.trans (Nat.le_succ b)

lemma choose_maxChooseAux_le (m k b : ℕ) (hk : 1 ≤ k) :
    (maxChooseAux m k b).choose k ≤ m := by
  induction b with
  | zero =>
    simp [maxChooseAux, Nat.choose_eq_zero_of_lt (by omega : 0 < k)]
  | succ b ih =>
    unfold maxChooseAux
    split_ifs with h
    · exact h
    · exact ih

lemma choose_maxChoose_le (m k : ℕ) (hk : 1 ≤ k) :
    (maxChoose m k).choose k ≤ m :=
  choose_maxChooseAux_le m k (m + k) hk

lemma le_maxChooseAux {m k b a : ℕ} (hab : a ≤ b) (h : a.choose k ≤ m) :
    a ≤ maxChooseAux m k b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; simp [maxChooseAux]
  | succ b ih =>
    unfold maxChooseAux
    split_ifs with hb
    · exact hab
    · rcases eq_or_lt_of_le hab with rfl | hlt
      · exact absurd h hb
      · exact ih (Nat.lt_succ_iff.mp hlt)

lemma le_choose_of_lt {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) : n ≤ n.choose j := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hj1 with rfl | hj2
    · simp
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hjn) with rfl | hjn'
      · rw [Nat.choose_succ_self_right]
      · have hj' : j = (j - 1) + 1 := by omega
        rw [hj', choose_add_one_add_one, ← hj']
        have h1 := ih hj1 hjn'
        have h2 : 1 ≤ n.choose (j - 1) := Nat.choose_pos (by omega)
        omega

lemma choose_succ_gt_of_maxChoose {m k : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    m < (maxChoose m k + 1).choose k := by
  by_contra h
  push_neg at h
  have hle : maxChoose m k + 1 ≤ m + k := by
    rcases lt_or_ge (maxChoose m k + 1) (k + 1) with hlt | hge
    · omega
    · have hch := le_choose_of_lt hk (by omega : k < maxChoose m k + 1)
      omega
  have := le_maxChooseAux hle h
  change maxChoose m k + 1 ≤ maxChoose m k at this
  omega

lemma maxChoose_spec {m k a : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hle : a.choose k ≤ m) (hlt : m < (a + 1).choose k) :
    maxChoose m k = a := by
  have h1 : (maxChoose m k).choose k ≤ m := choose_maxChoose_le m k hk
  have h2 : m < (maxChoose m k + 1).choose k := choose_succ_gt_of_maxChoose hk hm
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt' | hgt'
  · have := Nat.choose_le_choose k (show maxChoose m k + 1 ≤ a by omega)
    omega
  · have := Nat.choose_le_choose k (show a + 1 ≤ maxChoose m k by omega)
    omega

lemma lowerShadow_zero_left (k : ℕ) : lowerShadow 0 k = 0 := by
  cases k <;> rfl

lemma lowerShadow_zero_right (m : ℕ) : lowerShadow m 0 = 0 := by
  cases m <;> rfl

lemma lowerShadow_add_choose {a k r : ℕ} (hk : 1 ≤ k) (ha : k ≤ a)
    (hr : r < a.choose (k - 1)) :
    lowerShadow (a.choose k + r) k = a.choose (k - 1) + lowerShadow r (k - 1) := by
  cases k with
  | zero => omega
  | succ k' =>
    simp only [Nat.add_sub_cancel] at hr ⊢
    have hpos : 1 ≤ a.choose (k' + 1) + r := by
      have := Nat.choose_pos ha; omega
    have hlt : a.choose (k' + 1) + r < (a + 1).choose (k' + 1) := by
      rw [choose_add_one_add_one]; omega
    have hmc : maxChoose (a.choose (k' + 1) + r) (k' + 1) = a :=
      maxChoose_spec (by omega) hpos (Nat.le_add_right _ _) hlt
    obtain ⟨m', hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a.choose (k' + 1) + r ≠ 0)
    have hm' : a.choose (k' + 1) + r = m' + 1 := hm
    rw [hm']
    conv_lhs => unfold lowerShadow
    dsimp only
    rw [← hm', hmc, Nat.add_sub_cancel_left]

lemma lowerShadow_choose {a k : ℕ} (hk : 1 ≤ k) (ha : k ≤ a) :
    lowerShadow (a.choose k) k = a.choose (k - 1) := by
  have h := lowerShadow_add_choose hk ha (r := 0) (Nat.choose_pos (by omega))
  simpa [lowerShadow_zero_left] using h

lemma lowerShadow_lt_choose {a k m : ℕ} (hk : 1 ≤ k) (hm : m < a.choose k) :
    lowerShadow m k ≤ a.choose (k - 1) := by
  induction k generalizing a m with
  | zero => simp [lowerShadow]
  | succ k' ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp [lowerShadow_zero_left]
    · rcases lt_or_ge a (k' + 1) with hlt | hge
      · rw [Nat.choose_eq_zero_of_lt hlt] at hm; omega
      · rcases eq_or_lt_of_le hge with rfl | hgt
        · rw [Nat.choose_self] at hm; omega
        · set b := maxChoose m (k' + 1)
          have hb_le : b.choose (k' + 1) ≤ m := choose_maxChoose_le m (k' + 1) (by omega)
          have hb_lt : m < (b + 1).choose (k' + 1) := choose_succ_gt_of_maxChoose (by omega) hmpos
          have hmc_lt : b < a := by
            by_contra h
            push_neg at h
            have h2 := Nat.choose_le_choose (k' + 1) h
            omega
          have hrem : m - b.choose (k' + 1) < b.choose k' := by
            rw [choose_add_one_add_one] at hb_lt; omega
          cases m with
          | zero => omega
          | succ m' =>
            unfold lowerShadow
            change b.choose k' + lowerShadow (m' + 1 - b.choose (k' + 1)) k' ≤ a.choose k'
            rcases Nat.eq_zero_or_pos k' with rfl | hk'pos
            · simp [lowerShadow_zero_right]
            · have hih := ih hk'pos hrem
              have hstep : b.choose k' + b.choose (k' - 1) ≤ a.choose k' := by
                have hk'eq : k' = (k' - 1) + 1 := by omega
                have h1 : (b + 1).choose k' = b.choose (k' - 1) + b.choose k' := by
                  conv_lhs => rw [hk'eq, choose_add_one_add_one]
                  rw [← hk'eq]
                have h2 : (b + 1).choose k' ≤ a.choose k' :=
                  Nat.choose_le_choose k' (by omega)
                omega
              omega

lemma lowerShadow_mono (k : ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    lowerShadow m₁ k ≤ lowerShadow m₂ k := by
  induction k generalizing m₁ m₂ with
  | zero => simp [lowerShadow]
  | succ k' ih =>
    rcases Nat.eq_zero_or_pos m₁ with rfl | hm1
    · simp [lowerShadow_zero_left]
    · have hm2 : 1 ≤ m₂ := le_trans hm1 h
      set a₁ := maxChoose m₁ (k' + 1)
      set a₂ := maxChoose m₂ (k' + 1)
      have ha1_le : a₁.choose (k' + 1) ≤ m₁ := choose_maxChoose_le m₁ (k' + 1) (by omega)
      have ha1_lt : m₁ < (a₁ + 1).choose (k' + 1) := choose_succ_gt_of_maxChoose (by omega) hm1
      have ha2_le : a₂.choose (k' + 1) ≤ m₂ := choose_maxChoose_le m₂ (k' + 1) (by omega)
      have ha2_lt : m₂ < (a₂ + 1).choose (k' + 1) := choose_succ_gt_of_maxChoose (by omega) hm2
      have ha_le : a₁ ≤ a₂ := by
        by_contra hgt
        push_neg at hgt
        have := Nat.choose_le_choose (k' + 1) (show a₂ + 1 ≤ a₁ by omega)
        omega
      cases m₁ with
      | zero => omega
      | succ m₁' =>
        cases m₂ with
        | zero => omega
        | succ m₂' =>
          unfold lowerShadow
          change a₁.choose k' + lowerShadow (m₁' + 1 - a₁.choose (k' + 1)) k' ≤
                 a₂.choose k' + lowerShadow (m₂' + 1 - a₂.choose (k' + 1)) k'
          rcases eq_or_lt_of_le ha_le with heq | hlt
          · rw [heq]
            exact Nat.add_le_add_left (ih (Nat.sub_le_sub_right h _)) _
          · have hrem1 : m₁' + 1 - a₁.choose (k' + 1) < a₁.choose k' := by
              rw [choose_add_one_add_one] at ha1_lt; omega
            rcases Nat.eq_zero_or_pos k' with rfl | hk'pos
            · simp [lowerShadow_zero_right]
            · have hsub := lowerShadow_lt_choose hk'pos hrem1
              have hstep : a₁.choose k' + a₁.choose (k' - 1) ≤ a₂.choose k' := by
                have hk'eq : k' = (k' - 1) + 1 := by omega
                have h1 : (a₁ + 1).choose k' = a₁.choose (k' - 1) + a₁.choose k' := by
                  conv_lhs => rw [hk'eq, choose_add_one_add_one]
                  rw [← hk'eq]
                have h2 : (a₁ + 1).choose k' ≤ a₂.choose k' :=
                  Nat.choose_le_choose k' (by omega)
                omega
              omega

end Erdos776
