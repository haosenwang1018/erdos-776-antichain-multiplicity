module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Antichain
public import Mathlib.Tactic

@[expose] public section

open Finset Nat

namespace Erdos776

/-! ## Explicit 4-line antichain in `2^[Fin m]` on levels `{3, ..., m - 3}`

For `m ≥ 18` and `r ≤ min (2 * m - 5) (((m + 1) / 2).choose 2)`, we construct an explicit
antichain `𝒢 ⊆ Finset (Fin m)` with at least `r` sets of each size `k ∈ {3, ..., m - 3}`.

Construction:
Split `Fin m` into `{0, ..., m - 2}` and `last := Fin.last (m - 1)`.
- Lower half (`3 ≤ k ≤ m / 2`), all containing `last`:
  - `k = 3`: `{last, 0, x}` (`2 ≤ x < m - 1`), `{last, 1, x}` (`2 ≤ x < m - 1`), `{last, 0, 1}`.
    Total: `2 * (m - 3) + 1 = 2 * m - 5 ≥ r`.
  - `4 ≤ k ≤ m / 2`: `{last, k - 2} ∪ T` where `T ⊆ {k - 1, ..., m - 2}` has size `k - 2`.
    Total: `(m - k).choose (k - 2) ≥ ((m + 1) / 2).choose 2 ≥ r`.
- Upper half (`m / 2 < k ≤ m - 3`), none containing `last`:
  Take `{0, ..., m - 2} \ (S \ {last})` for each `S` in the lower half of size `m - k`.
  Since `3 ≤ m - k ≤ m / 2`, this has the exact same cardinality `≥ r` at every level `k`.
-/

/-- Helper: `choose` monotonicity for the lower half `4 ≤ k ≤ m / 2`. -/
lemma choose_lower_half_ge {m k : ℕ} (hk4 : 4 ≤ k) (hkm : k ≤ m / 2) :
    ((m + 1) / 2).choose 2 ≤ (m - k).choose (k - 2) := by
  -- Note m - k ≥ (m + 1) / 2 and 2 ≤ k - 2 ≤ (m - k) - 2!
  have hmk : (m + 1) / 2 ≤ m - k := by omega
  have hk2 : 2 ≤ k - 2 := by omega
  have hk_le : k - 2 ≤ (m - k) - 2 := by omega
  -- For any N ≥ 4 and 2 ≤ j ≤ N - 2, N.choose 2 ≤ N.choose j!
  have hmid : ∀ N j, 2 ≤ j → j ≤ N - 2 → N.choose 2 ≤ N.choose j := by
    intro N j hj1 hj2
    have hN4 : 4 ≤ N := by omega
    -- Use unimodality: Nat.choose_le_choose_of_le_half? Or direct induction on N!
    -- Even simpler: by symmetry reduce to j ≤ N / 2, then induction on j from 2 upward!
    wlog hj_half : j ≤ N / 2 generalizing j
    · have hsym : N.choose j = N.choose (N - j) := (Nat.choose_symm (by omega)).symm
      rw [hsym]
      exact this (N - j) (by omega) (by omega) (by omega)
    · -- Induction on j from 2 up to N / 2: at each step (j' + 1) ≤ N / 2,
      -- N.choose j' ≤ N.choose (j' + 1) because (j' + 1) * N.choose (j' + 1) = (N - j') * N.choose j'
      -- and j' + 1 ≤ N - j'!
      induction j with
      | zero => omega
      | succ j' ih =>
        rcases eq_or_lt_of_le hj1 with heq | hgt
        · rw [← heq]
        · have hprev := ih (by omega) (by omega) (by omega)
          have hstep := Nat.choose_succ_right_eq N j'
          -- hstep : N.choose (j' + 1) * (j' + 1) = N.choose j' * (N - j')
          have hle : j' + 1 ≤ N - j' := by omega
          have hmul : N.choose j' * (j' + 1) ≤ N.choose (j' + 1) * (j' + 1) := by
            rw [hstep]; exact Nat.mul_le_mul_left _ hle
          exact le_trans hprev (Nat.le_of_mul_le_mul_right hmul (by omega))
  exact le_trans (Nat.choose_le_choose 2 hmk) (hmid (m - k) (k - 2) hk2 hk_le)

/-- Explicit antichain in `2^[Fin m]` with at least `r` sets on each level `k ∈ {3, ..., m - 3}`. -/
theorem explicit_antichain_inner (m r : ℕ) (hm : 18 ≤ m)
    (hrm : r ≤ 2 * m - 5) (hrm2 : r ≤ ((m + 1) / 2).choose 2) :
    ∃ 𝒢 : Finset (Finset (Fin m)),
      IsAntichain (· ⊆ ·) (𝒢 : Set (Finset (Fin m))) ∧
      ∀ k, 3 ≤ k → k ≤ m - 3 → r ≤ (𝒢.filter (fun A => A.card = k)).card := by
  classical
  have hm_pos : 0 < m := by omega
  let last : Fin m := ⟨m - 1, by omega⟩
  -- Lower level family for 3 ≤ k ≤ m / 2
  let lowLevel (k : ℕ) : Finset (Finset (Fin m)) :=
    if k = 3 then
      ((univ : Finset (Fin m)).powersetCard 3).filter
        (fun A => last ∈ A ∧ (⟨0, by omega⟩ ∈ A ∨ ⟨1, by omega⟩ ∈ A))
    else
      ((univ : Finset (Fin m)).powersetCard k).filter
        (fun A => last ∈ A ∧ (∃ h : k - 2 < m, ⟨k - 2, h⟩ ∈ A) ∧
                  ∀ x ∈ A, k - 2 ≤ x.val)
  -- Lower half: union over k ∈ Icc 3 (m / 2)
  let lowFam : Finset (Finset (Fin m)) := (Icc 3 (m / 2)).biUnion lowLevel
  -- Complement inside {0, ..., m - 2} = univ.erase last
  let base : Finset (Fin m) := univ.erase last
  let comp (A : Finset (Fin m)) : Finset (Fin m) := base \ (A.erase last)
  -- Upper half: complements of lowLevel (m - k) for k ∈ Icc (m / 2 + 1) (m - 3)
  let upFam : Finset (Finset (Fin m)) :=
    ((Icc (m / 2 + 1) (m - 3)).biUnion (fun k => lowLevel (m - k))).image comp
  let 𝒢 : Finset (Finset (Fin m)) := lowFam ∪ upFam
  -- Basic properties of lowLevel
  have hlow_card : ∀ k ∈ Icc 3 (m / 2), ∀ A ∈ lowLevel k, A.card = k := by
    intro k _ A hA
    unfold lowLevel at hA
    split_ifs at hA with hk3
    · subst hk3; exact (mem_powersetCard.mp (mem_filter.mp hA).1).2
    · exact (mem_powersetCard.mp (mem_filter.mp hA).1).2
  have hlow_last : ∀ k ∈ Icc 3 (m / 2), ∀ A ∈ lowLevel k, last ∈ A := by
    intro k _ A hA
    unfold lowLevel at hA
    split_ifs at hA
    · exact (mem_filter.mp hA).2.1
    · exact (mem_filter.mp hA).2.1
  have hlow_anti : IsAntichain (· ⊆ ·) (lowFam : Set (Finset (Fin m))) := by
    intro A hA B hB hne hsub
    simp only [mem_coe, lowFam, mem_biUnion, mem_Icc] at hA hB
    obtain ⟨k₁, hk₁, hA₁⟩ := hA
    obtain ⟨k₂, hk₂, hB₂⟩ := hB
    have hcA : A.card = k₁ := hlow_card k₁ (mem_Icc.mpr hk₁) A hA₁
    have hcB : B.card = k₂ := hlow_card k₂ (mem_Icc.mpr hk₂) B hB₂
    have hlt : k₁ < k₂ := by
      have hle : k₁ ≤ k₂ := hcA ▸ hcB ▸ card_le_card hsub
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact absurd (eq_of_subset_of_card_le hsub (by omega)) hne
      · exact hlt
    -- Since k₁ < k₂, k₂ ≥ 4, so every x ∈ B has k₂ - 2 ≤ x.val!
    have hk2_ne3 : k₂ ≠ 3 := by omega
    unfold lowLevel at hB₂
    rw [if_neg hk2_ne3] at hB₂
    have hBmin : ∀ x ∈ B, k₂ - 2 ≤ x.val := (mem_filter.mp hB₂).2.2.2
    -- Meanwhile A has an element with val ≤ k₁ - 2 < k₂ - 2 (or val ≤ 1 < k₂ - 2 if k₁ = 3)!
    unfold lowLevel at hA₁
    split_ifs at hA₁ with hk1_3
    · rcases (mem_filter.mp hA₁).2.2 with h0 | h1
      · have := hBmin ⟨0, by omega⟩ (hsub h0); simp at this; omega
      · have := hBmin ⟨1, by omega⟩ (hsub h1); simp at this; omega
    · obtain ⟨h_lt, hmem⟩ := (mem_filter.mp hA₁).2.2.1
      have := hBmin ⟨k₁ - 2, h_lt⟩ (hsub hmem); simp at this; omega
  -- Properties of comp on sets containing last
  have hcomp_not_last : ∀ A, last ∉ comp A := by
    intro A h; exact (notMem_erase last univ) (mem_sdiff.mp h).1
  have hcomp_card : ∀ A : Finset (Fin m), last ∈ A → (comp A).card = m - A.card := by
    intro A hlast
    have hsub : A.erase last ⊆ base := fun x hx =>
      mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ x⟩
    have hcard_base : base.card = m - 1 := by
      rw [card_erase_of_mem (mem_univ last), Finset.card_univ, Fintype.card_fin]
    have hcard_er : (A.erase last).card = A.card - 1 := card_erase_of_mem hlast
    have hA_pos : 1 ≤ A.card := card_pos.mpr ⟨last, hlast⟩
    rw [card_sdiff_of_subset hsub, hcard_base, hcard_er]; omega
  have hcomp_inj : Set.InjOn comp (lowFam : Set (Finset (Fin m))) := by
    intro A hA B hB hab
    simp only [mem_coe, lowFam, mem_biUnion] at hA hB
    obtain ⟨k₁, hk₁, hA₁⟩ := hA
    obtain ⟨k₂, hk₂, hB₂⟩ := hB
    have hAlast : last ∈ A := hlow_last k₁ hk₁ A hA₁
    have hBlast : last ∈ B := hlow_last k₂ hk₂ B hB₂
    have hsubA : A.erase last ⊆ base := fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ x⟩
    have hsubB : B.erase last ⊆ base := fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ x⟩
    have her : A.erase last = B.erase last := by
      rw [← Finset.sdiff_sdiff_eq_self hsubA, ← Finset.sdiff_sdiff_eq_self hsubB]
      exact congrArg (fun X => base \ X) hab
    rw [← insert_erase hAlast, ← insert_erase hBlast, her]
  -- Upper half is also an antichain!
  have hup_anti : IsAntichain (· ⊆ ·) (upFam : Set (Finset (Fin m))) := by
    intro X hX Y hY hne hsub
    simp only [mem_coe, upFam, mem_image, mem_biUnion, mem_Icc] at hX hY
    obtain ⟨A, ⟨k₁, hk₁, hA₁⟩, rfl⟩ := hX
    obtain ⟨B, ⟨k₂, hk₂, hB₂⟩, rfl⟩ := hY
    have hA_low : A ∈ lowFam := mem_biUnion.mpr ⟨m - k₁, mem_Icc.mpr (by omega), hA₁⟩
    have hB_low : B ∈ lowFam := mem_biUnion.mpr ⟨m - k₂, mem_Icc.mpr (by omega), hB₂⟩
    have hAlast : last ∈ A := hlow_last (m - k₁) (mem_Icc.mpr (by omega)) A hA₁
    have hBlast : last ∈ B := hlow_last (m - k₂) (mem_Icc.mpr (by omega)) B hB₂
    have hBA : B ⊆ A := by
      intro x hx
      by_cases hxl : x = last
      · exact hxl ▸ hAlast
      · exact Classical.byContradiction fun hxA => by
          have hx_cA : x ∈ comp A := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxl, mem_univ x⟩,
            fun h => hxA (mem_erase.mp h).2⟩
          have hx_cB : x ∈ comp B := hsub hx_cA
          exact (mem_sdiff.mp hx_cB).2 (mem_erase.mpr ⟨hxl, hx⟩)
    have hBA_ne : B ≠ A := fun heq => hne (by rw [heq])
    exact hlow_anti hB_low hA_low hBA_ne hBA
  -- Combine lowFam and upFam into 𝒢: prove 𝒢 is an antichain!
  have h𝒢_anti : IsAntichain (· ⊆ ·) (𝒢 : Set (Finset (Fin m))) := by
    intro X hX Y hY hne hsub
    simp only [mem_coe, 𝒢, mem_union] at hX hY
    rcases hX with hXl | hXu <;> rcases hY with hYl | hYu
    · exact hlow_anti hXl hYl hne hsub
    · -- X ∈ lowFam (contains last), Y ∈ upFam (does not contain last): impossible!
      obtain ⟨k, hk, hXk⟩ := mem_biUnion.mp hXl
      have hXlast : last ∈ X := hlow_last k hk X hXk
      obtain ⟨B, _, rfl⟩ := mem_image.mp hYu
      exact hcomp_not_last B (hsub hXlast)
    · -- X ∈ upFam (card ≥ m/2 + 1), Y ∈ lowFam (card ≤ m/2): impossible by cardinality!
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hXu
      obtain ⟨k₁, hk₁, hA₁⟩ := mem_biUnion.mp hA
      have hk₁' := mem_Icc.mp hk₁
      have hXc : (comp A).card = k₁ := by
        rw [hcomp_card A (hlow_last (m - k₁) (mem_Icc.mpr (by omega)) A hA₁),
            hlow_card (m - k₁) (mem_Icc.mpr (by omega)) A hA₁]
        omega
      obtain ⟨k₂, hk₂, hY₂⟩ := mem_biUnion.mp hYl
      have hk₂' := mem_Icc.mp hk₂
      have hYc : Y.card = k₂ := hlow_card k₂ hk₂ Y hY₂
      have := card_le_card hsub
      omega
    · exact hup_anti hXu hYu hne hsub
  -- Cardinality lower bound on each level lowLevel k for 3 ≤ k ≤ m / 2
  have hlow_size : ∀ k, 3 ≤ k → k ≤ m / 2 → r ≤ (lowLevel k).card := by
    intro k hk3 hkm
    unfold lowLevel
    split_ifs with hk_eq
    · subst hk_eq
      -- k = 3: count {last, 0, x} (2 ≤ x < m-1), {last, 1, x} (2 ≤ x < m-1), {last, 0, 1}
      let f0 (x : Fin m) : Finset (Fin m) := {last, ⟨0, by omega⟩, x}
      let f1 (x : Fin m) : Finset (Fin m) := {last, ⟨1, by omega⟩, x}
      let mid : Finset (Fin m) := univ.filter (fun x : Fin m => 2 ≤ x.val ∧ x.val < m - 1)
      have hmid_card : mid.card = m - 3 := by
        have hbij : mid.card = (Ico 2 (m - 1)).card := by
          refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
          · intro x hx; rw [mem_Ico]; exact (mem_filter.mp hx).2
          · intro x _ y _ hxy; exact Fin.ext hxy
          · intro b hb; rw [mem_Ico] at hb
            exact ⟨⟨b, by omega⟩, mem_filter.mpr ⟨mem_univ _, hb⟩, rfl⟩
        rw [hbij, Nat.card_Ico]; omega
      let S0 := mid.image f0
      let S1 := mid.image f1
      let S2 : Finset (Finset (Fin m)) := {{last, ⟨0, by omega⟩, ⟨1, by omega⟩}}
      have hS0_sub : S0 ⊆ ((univ : Finset (Fin m)).powersetCard 3).filter
          (fun A => last ∈ A ∧ (⟨0, by omega⟩ ∈ A ∨ ⟨1, by omega⟩ ∈ A)) := by
        intro A hA
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hA
        have hx' := (mem_filter.mp hx).2
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, by simp [f0], Or.inl (by simp [f0])⟩
        have h1 : last ≠ ⟨0, by omega⟩ := by intro h; have := congrArg Fin.val h; simp [last] at this; omega
        have h2 : last ≠ x := by intro h; have := congrArg Fin.val h; simp [last] at this; omega
        have h3 : (⟨0, by omega⟩ : Fin m) ≠ x := by intro h; have := congrArg Fin.val h; simp at this; omega
        simp [f0, card_insert_of_notMem, h1, h2, h3]
      have hS1_sub : S1 ⊆ ((univ : Finset (Fin m)).powersetCard 3).filter
          (fun A => last ∈ A ∧ (⟨0, by omega⟩ ∈ A ∨ ⟨1, by omega⟩ ∈ A)) := by
        intro A hA
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hA
        have hx' := (mem_filter.mp hx).2
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, by simp [f1], Or.inr (by simp [f1])⟩
        have h1 : last ≠ ⟨1, by omega⟩ := by intro h; have := congrArg Fin.val h; simp [last] at this; omega
        have h2 : last ≠ x := by intro h; have := congrArg Fin.val h; simp [last] at this; omega
        have h3 : (⟨1, by omega⟩ : Fin m) ≠ x := by intro h; have := congrArg Fin.val h; simp at this; omega
        simp [f1, card_insert_of_notMem, h1, h2, h3]
      have hS2_sub : S2 ⊆ ((univ : Finset (Fin m)).powersetCard 3).filter
          (fun A => last ∈ A ∧ (⟨0, by omega⟩ ∈ A ∨ ⟨1, by omega⟩ ∈ A)) := by
        intro A hA
        rw [mem_singleton.mp hA]
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, by simp, Or.inl (by simp)⟩
        have h1 : last ≠ ⟨0, by omega⟩ := by intro h; have := congrArg Fin.val h; simp [last] at this; omega
        have h2 : last ≠ ⟨1, by omega⟩ := by intro h; have := congrArg Fin.val h; simp [last] at this; omega
        have h3 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by intro h; have := congrArg Fin.val h; simp at this
        simp [card_insert_of_notMem, h1, h2, h3]
      have hS0_card : S0.card = m - 3 := by
        rw [Finset.card_image_of_injOn, hmid_card]
        intro x hx y hy hxy
        have hx' := (mem_filter.mp hx).2
        have hmem : x ∈ f0 y := hxy ▸ (by simp [f0])
        simp only [f0, mem_insert, mem_singleton] at hmem
        rcases hmem with h1 | h2 | h3
        · have := congrArg Fin.val h1; simp [last] at this; omega
        · have := congrArg Fin.val h2; simp at this; omega
        · exact h3
      have hS1_card : S1.card = m - 3 := by
        rw [Finset.card_image_of_injOn, hmid_card]
        intro x hx y hy hxy
        have hx' := (mem_filter.mp hx).2
        have hmem : x ∈ f1 y := hxy ▸ (by simp [f1])
        simp only [f1, mem_insert, mem_singleton] at hmem
        rcases hmem with h1 | h2 | h3
        · have := congrArg Fin.val h1; simp [last] at this; omega
        · have := congrArg Fin.val h2; simp at this; omega
        · exact h3
      have hdisj01 : Disjoint S0 S1 := by
        rw [disjoint_left]
        intro A h0 h1
        obtain ⟨x, hx, rfl⟩ := mem_image.mp h0
        obtain ⟨y, hy, hy0⟩ := mem_image.mp h1
        have hx' := (mem_filter.mp hx).2
        have hmem : (⟨1, by omega⟩ : Fin m) ∈ f0 x := hy0 ▸ (by simp [f1])
        simp only [f0, mem_insert, mem_singleton] at hmem
        rcases hmem with h1 | h2 | h3
        · have := congrArg Fin.val h1; simp [last] at this; omega
        · have := congrArg Fin.val h2; simp at this
        · have := congrArg Fin.val h3; simp at this; omega
      have hdisj01_2 : Disjoint (S0 ∪ S1) S2 := by
        rw [disjoint_right]
        intro A h2 h01
        rw [mem_singleton.mp h2] at h01
        rcases mem_union.mp h01 with h0 | h1
        · obtain ⟨x, hx, hxA⟩ := mem_image.mp h0
          have hx' := (mem_filter.mp hx).2
          have hmem : x ∈ ({last, ⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin m)) := hxA ▸ (by simp [f0])
          simp only [mem_insert, mem_singleton] at hmem
          rcases hmem with h | h | h
          · have := congrArg Fin.val h; simp [last] at this; omega
          · have := congrArg Fin.val h; simp at this; omega
          · have := congrArg Fin.val h; simp at this; omega
        · obtain ⟨x, hx, hxA⟩ := mem_image.mp h1
          have hx' := (mem_filter.mp hx).2
          have hmem : x ∈ ({last, ⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin m)) := hxA ▸ (by simp [f1])
          simp only [mem_insert, mem_singleton] at hmem
          rcases hmem with h | h | h
          · have := congrArg Fin.val h; simp [last] at this; omega
          · have := congrArg Fin.val h; simp at this; omega
          · have := congrArg Fin.val h; simp at this; omega
      have hsub_all : (S0 ∪ S1) ∪ S2 ⊆ ((univ : Finset (Fin m)).powersetCard 3).filter
          (fun A => last ∈ A ∧ (⟨0, by omega⟩ ∈ A ∨ ⟨1, by omega⟩ ∈ A)) :=
        union_subset (union_subset hS0_sub hS1_sub) hS2_sub
      have hcard_all : ((S0 ∪ S1) ∪ S2).card = 2 * m - 5 := by
        rw [card_union_of_disjoint hdisj01_2, card_union_of_disjoint hdisj01, hS0_card, hS1_card, card_singleton]
        omega
      have := card_le_card hsub_all
      omega
    · -- 4 ≤ k ≤ m / 2: embed powersetCard (k - 2) {x | k - 1 ≤ x.val < m - 1}
      have hk4 : 4 ≤ k := by omega
      let tail : Finset (Fin m) := univ.filter (fun x : Fin m => k - 1 ≤ x.val ∧ x.val < m - 1)
      have htail_card : tail.card = m - k := by
        have hbij : tail.card = (Ico (k - 1) (m - 1)).card := by
          refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
          · intro x hx; rw [mem_Ico]; exact (mem_filter.mp hx).2
          · intro x _ y _ hxy; exact Fin.ext hxy
          · intro b hb; rw [mem_Ico] at hb
            exact ⟨⟨b, by omega⟩, mem_filter.mpr ⟨mem_univ _, hb⟩, rfl⟩
        rw [hbij, Nat.card_Ico]; omega
      let piv : Fin m := ⟨k - 2, by omega⟩
      let mkSet (T : Finset (Fin m)) : Finset (Fin m) := insert last (insert piv T)
      let img := (tail.powersetCard (k - 2)).image mkSet
      have himg_sub : img ⊆ ((univ : Finset (Fin m)).powersetCard k).filter
          (fun A => last ∈ A ∧ (∃ h : k - 2 < m, ⟨k - 2, h⟩ ∈ A) ∧ ∀ x ∈ A, k - 2 ≤ x.val) := by
        intro A hA
        obtain ⟨T, hT, rfl⟩ := mem_image.mp hA
        obtain ⟨hTsub, hTcard⟩ := mem_powersetCard.mp hT
        have hlast_not : last ∉ insert piv T := by
          intro h
          rcases mem_insert.mp h with h1 | h2
          · have := congrArg Fin.val h1; simp [last, piv] at this; omega
          · have := (mem_filter.mp (hTsub h2)).2; simp [last] at this
        have hpiv_not : piv ∉ T := by
          intro h
          have := (mem_filter.mp (hTsub h)).2; simp [piv] at this; omega
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
          mem_insert_self _ _, ⟨by omega, mem_insert_of_mem (mem_insert_self _ _)⟩, ?_⟩
        · rw [card_insert_of_notMem hlast_not, card_insert_of_notMem hpiv_not, hTcard]; omega
        · intro x hx
          rcases mem_insert.mp hx with rfl | hx1
          · simp [last]; omega
          · rcases mem_insert.mp hx1 with rfl | hx2
            · simp [piv]
            · have := (mem_filter.mp (hTsub hx2)).2; omega
      have himg_card : img.card = (m - k).choose (k - 2) := by
        rw [Finset.card_image_of_injOn, card_powersetCard, htail_card]
        intro T₁ hT₁ T₂ hT₂ heq
        have hT₁sub := (mem_powersetCard.mp hT₁).1
        have hT₂sub := (mem_powersetCard.mp hT₂).1
        ext x
        constructor
        · intro hx
          have hx' := (mem_filter.mp (hT₁sub hx)).2
          have hmem : x ∈ mkSet T₂ := heq ▸ mem_insert_of_mem (mem_insert_of_mem hx)
          rcases mem_insert.mp hmem with h1 | h2
          · subst h1; simp [last] at hx'
          · rcases mem_insert.mp h2 with h3 | h4
            · subst h3; simp [piv] at hx'; omega
            · exact h4
        · intro hx
          have hx' := (mem_filter.mp (hT₂sub hx)).2
          have hmem : x ∈ mkSet T₁ := heq.symm ▸ mem_insert_of_mem (mem_insert_of_mem hx)
          rcases mem_insert.mp hmem with h1 | h2
          · subst h1; simp [last] at hx'
          · rcases mem_insert.mp h2 with h3 | h4
            · subst h3; simp [piv] at hx'; omega
            · exact h4
      have hle1 := card_le_card himg_sub
      rw [himg_card] at hle1
      have hle2 := choose_lower_half_ge hk4 hkm
      omega
  -- Final: check cardinality on every level k ∈ {3, ..., m - 3}
  refine ⟨𝒢, h𝒢_anti, fun k hk3 hkm3 => ?_⟩
  rcases le_or_gt k (m / 2) with hlow | hup
  · have hsub : lowLevel k ⊆ 𝒢.filter (fun A => A.card = k) := by
      intro A hA
      exact mem_filter.mpr ⟨mem_union_left _ (mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨hk3, hlow⟩, hA⟩),
        hlow_card k (mem_Icc.mpr ⟨hk3, hlow⟩) A hA⟩
    exact le_trans (hlow_size k hk3 hlow) (card_le_card hsub)
  · have hmk3 : 3 ≤ m - k := by omega
    have hmkm : m - k ≤ m / 2 := by omega
    have hsub : (lowLevel (m - k)).image comp ⊆ 𝒢.filter (fun A => A.card = k) := by
      intro X hX
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
      have hA_card : A.card = m - k := hlow_card (m - k) (mem_Icc.mpr ⟨hmk3, hmkm⟩) A hA
      have hA_last : last ∈ A := hlow_last (m - k) (mem_Icc.mpr ⟨hmk3, hmkm⟩) A hA
      refine mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem comp
        (mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨by omega, hkm3⟩, hA⟩)), ?_⟩
      rw [hcomp_card A hA_last, hA_card]; omega
    have hinj : Set.InjOn comp (lowLevel (m - k) : Set (Finset (Fin m))) :=
      hcomp_inj.mono (fun A hA => mem_biUnion.mpr ⟨m - k, mem_Icc.mpr ⟨hmk3, hmkm⟩, hA⟩)
    have hcard_eq : ((lowLevel (m - k)).image comp).card = (lowLevel (m - k)).card :=
      card_image_of_injOn hinj
    exact le_trans (hlow_size (m - k) hmk3 hmkm) (hcard_eq ▸ card_le_card hsub)

end Erdos776
