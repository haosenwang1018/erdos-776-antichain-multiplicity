module

public import Erdos776.DGH
public import Erdos776.ShadowIdentities

@[expose] public section

open Finset Nat
open scoped FinsetFamily

namespace Erdos776

/-! ## Problem Definition, Lemma 1 (Level Reduction), and Proposition 1 (Lower Bound) -/

/-- `n` is `r`-good if there exists an antichain `ℱ ⊆ 2^[Fin n]` with `n - 3` distinct set sizes,
each occurring at least `r` times. -/
def IsRGood (r n : ℕ) : Prop :=
  ∃ ℱ : Finset (Finset (Fin n)),
    IsAntichain (· ⊆ ·) (ℱ : Set (Finset (Fin n))) ∧
    (ℱ.image Finset.card).card = n - 3 ∧
    ∀ k ∈ ℱ.image Finset.card, r ≤ (ℱ.filter (fun A => A.card = k)).card

/-- Complementation of an antichain in `2^[Fin n]` is an antichain with mirrored sizes. -/
lemma antichain_compl {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hanti : IsAntichain (· ⊆ ·) (ℱ : Set (Finset (Fin n)))) :
    IsAntichain (· ⊆ ·) ((ℱ.image (fun A => univ \ A)) : Set (Finset (Fin n))) := by
  intro X hX Y hY hne hXY
  obtain ⟨A, hA, rfl⟩ := mem_image.mp (mem_coe.mp hX)
  obtain ⟨B, hB, rfl⟩ := mem_image.mp (mem_coe.mp hY)
  have hBA : B ⊆ A := by
    intro x hx
    exact Classical.byContradiction fun hxA =>
      (mem_sdiff.mp (hXY (mem_sdiff.mpr ⟨mem_univ x, hxA⟩))).2 hx
  have hBA_ne : B ≠ A := fun heq => hne (by rw [heq])
  exact hanti hB hA hBA_ne hBA

lemma card_filter_compl {n k : ℕ} (hk : k ≤ n) (ℱ : Finset (Finset (Fin n))) :
    ((ℱ.image (fun A => univ \ A)).filter (fun A => A.card = k)).card =
    (ℱ.filter (fun A => A.card = n - k)).card := by
  have hinj : Function.Injective (fun A : Finset (Fin n) => univ \ A) := by
    intro A B hab
    have h1 := congrArg (fun S => univ \ S) hab
    simpa [Finset.sdiff_sdiff_eq_self (subset_univ A), Finset.sdiff_sdiff_eq_self (subset_univ B)] using h1
  refine Finset.card_bij (fun X _ => univ \ X) ?_ ?_ ?_
  · intro X hX
    obtain ⟨hXimg, hXc⟩ := mem_filter.mp hX
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hXimg
    have hinv : univ \ (univ \ A) = A := Finset.sdiff_sdiff_eq_self (subset_univ A)
    rw [hinv]
    refine mem_filter.mpr ⟨hA, ?_⟩
    have hca : (univ \ A).card = n - A.card := by
      rw [card_sdiff_of_subset (subset_univ A), Finset.card_univ, Fintype.card_fin]
    have hle : A.card ≤ n := by simpa using card_le_univ A
    omega
  · intro X _ Y _ hxy; exact hinj hxy
  · intro A hA
    obtain ⟨hAℱ, hAc⟩ := mem_filter.mp hA
    refine ⟨univ \ A, mem_filter.mpr ⟨mem_image_of_mem _ hAℱ, ?_⟩, Finset.sdiff_sdiff_eq_self (subset_univ A)⟩
    rw [card_sdiff_of_subset (subset_univ A), Finset.card_univ, Fintype.card_fin, hAc]; omega

/-- **Lemma 1 (Level Reduction):** For `r ≥ 3` and `n ≥ 5`, any antichain witnessing `IsRGood r n`
must have occurring set sizes equal to `Icc 2 (n - 2)`. -/
lemma level_reduction {r n : ℕ} (hr : 3 ≤ r) (hn : 5 ≤ n)
    {ℱ : Finset (Finset (Fin n))}
    (hanti : IsAntichain (· ⊆ ·) (ℱ : Set (Finset (Fin n))))
    (hsz : (ℱ.image Finset.card).card = n - 3)
    (hmult : ∀ k ∈ ℱ.image Finset.card, r ≤ (ℱ.filter (fun A => A.card = k)).card) :
    ℱ.image Finset.card = Icc 2 (n - 2) := by
  classical
  have hnot_zero : 0 ∉ ℱ.image Finset.card := by
    intro h0
    have hge := hmult 0 h0
    have hle : (ℱ.filter (fun A => A.card = 0)).card ≤ 1 := by
      have hsub : ℱ.filter (fun A => A.card = 0) ⊆ {∅} := fun A hA =>
        mem_singleton.mpr (Finset.card_eq_zero.mp (mem_filter.mp hA).2)
      exact le_trans (card_le_card hsub) (by simp)
    omega
  have hnot_n : n ∉ ℱ.image Finset.card := by
    intro hn_mem
    have hge := hmult n hn_mem
    have hle : (ℱ.filter (fun A => A.card = n)).card ≤ 1 := by
      have hsub : ℱ.filter (fun A => A.card = n) ⊆ {univ} := fun A hA =>
        mem_singleton.mpr (eq_univ_of_card A (by rw [Fintype.card_fin]; exact (mem_filter.mp hA).2))
      exact le_trans (card_le_card hsub) (by simp)
    omega
  -- Helper: level 1 cannot appear in any antichain with ≥ n - 3 levels of multiplicity ≥ r (r ≥ 4).
  have hno_one : ∀ (𝒢 : Finset (Finset (Fin n))),
      IsAntichain (· ⊆ ·) (𝒢 : Set (Finset (Fin n))) →
      (𝒢.image Finset.card).card = n - 3 →
      (∀ k ∈ 𝒢.image Finset.card, r ≤ (𝒢.filter (fun A => A.card = k)).card) →
      1 ∉ 𝒢.image Finset.card := by
    intro 𝒢 hGa hGs hGm h1
    let S1 := 𝒢.filter (fun A => A.card = 1)
    let X : Finset (Fin n) := S1.biUnion id
    have hXcard : r ≤ X.card := by
      have hinj : (S1.card : ℕ) ≤ X.card := by
        -- Each A ∈ S1 is {a} for a unique a ∈ X!
        have hsub : S1 ⊆ X.image (fun a => ({a} : Finset (Fin n))) := by
          intro A hA
          obtain ⟨a, rfl⟩ := card_eq_one.mp (mem_filter.mp hA).2
          exact mem_image_of_mem _ (mem_biUnion.mpr ⟨{a}, hA, mem_singleton_self a⟩)
        exact le_trans (card_le_card hsub) card_image_le
      exact le_trans (hGm 1 h1) hinj
    -- Every A ∈ 𝒢 with A.card ≥ 2 is disjoint from X
    have hdisj_X : ∀ A ∈ 𝒢, 2 ≤ A.card → Disjoint A X := by
      intro A hA hAc
      rw [disjoint_right]
      intro x hx hxA
      obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx
      obtain ⟨hB𝒢, hBc⟩ := mem_filter.mp hB
      obtain ⟨b, rfl⟩ := card_eq_one.mp hBc
      have hxb : x = b := mem_singleton.mp hxB
      subst hxb
      have hBA : ({x} : Finset (Fin n)) ⊆ A := singleton_subset_iff.mpr hxA
      have hne : ({x} : Finset (Fin n)) ≠ A := fun heq => by rw [← heq] at hAc; simp at hAc
      exact hGa hB𝒢 hA hne hBA
    -- Hence every k ∈ (𝒢.image card) \ {1} satisfies 2 ≤ k ≤ n - r - 1!
    have hsub_icc : (𝒢.image Finset.card).erase 1 ⊆ Icc 2 (n - r - 1) := by
      intro k hk
      obtain ⟨hk_ne1, hk_mem⟩ := mem_erase.mp hk
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hk_mem
      have hne0 : A.card ≠ 0 := by
        intro h0
        have hge := hGm 0 (h0 ▸ hk_mem)
        have hle : (𝒢.filter (fun B => B.card = 0)).card ≤ 1 := by
          have hsub : 𝒢.filter (fun B => B.card = 0) ⊆ {∅} := fun B hB =>
            mem_singleton.mpr (Finset.card_eq_zero.mp (mem_filter.mp hB).2)
          exact le_trans (card_le_card hsub) (by simp)
        omega
      have hge2 : 2 ≤ A.card := by omega
      have hsub_compl : A ⊆ univ \ X := by
        intro x hx
        exact mem_sdiff.mpr ⟨mem_univ x, disjoint_left.mp (hdisj_X A hA hge2) hx⟩
      have hle_nr : A.card ≤ n - r := by
        have h1 := card_le_card hsub_compl
        rw [card_sdiff_of_subset (subset_univ X), Finset.card_univ, Fintype.card_fin] at h1
        omega
      have hne_nr : A.card ≠ n - r := by
        intro heq
        have hge_r := hGm (n - r) (heq ▸ hk_mem)
        have hXeq : X.card = r := by
          have h1 := card_le_card hsub_compl
          rw [card_sdiff_of_subset (subset_univ X), Finset.card_univ, Fintype.card_fin] at h1
          omega
        have hsub1 : 𝒢.filter (fun B => B.card = n - r) ⊆ {univ \ X} := by
          intro B hB
          obtain ⟨hB𝒢, hBc⟩ := mem_filter.mp hB
          have hBsub : B ⊆ univ \ X := fun x hx =>
            mem_sdiff.mpr ⟨mem_univ x, disjoint_left.mp (hdisj_X B hB𝒢 (by omega)) hx⟩
          have hc_eq : (univ \ X).card = n - r := by
            rw [card_sdiff_of_subset (subset_univ X), Finset.card_univ, Fintype.card_fin, hXeq]
          exact mem_singleton.mpr (eq_of_subset_of_card_le hBsub (by omega))
        have := card_le_card hsub1
        simp at this; omega
      exact mem_Icc.mpr ⟨hge2, by omega⟩
    have hcard_er := card_le_card hsub_icc
    rw [card_erase_of_mem h1, hGs, Nat.card_Icc] at hcard_er
    have hn_ge : r ≤ n := by
      have h1 : X.card ≤ n := by simpa using card_le_univ X
      omega
    omega
  have hnot_one : 1 ∉ ℱ.image Finset.card := hno_one ℱ hanti hsz hmult
  have hnot_nm1 : n - 1 ∉ ℱ.image Finset.card := by
    intro hnm1
    let 𝒢 := ℱ.image (fun A => univ \ A)
    have hGa := antichain_compl hanti
    have hGimg : 𝒢.image Finset.card = (ℱ.image Finset.card).image (fun k => n - k) := by
      ext k
      simp only [𝒢, mem_image]
      constructor
      · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
        exact ⟨A.card, ⟨A, hA, rfl⟩, by rw [card_sdiff_of_subset (subset_univ A), Finset.card_univ, Fintype.card_fin]⟩
      · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
        exact ⟨univ \ A, ⟨A, hA, rfl⟩, by rw [card_sdiff_of_subset (subset_univ A), Finset.card_univ, Fintype.card_fin]⟩
    have hGs : (𝒢.image Finset.card).card = n - 3 := by
      rw [hGimg, Finset.card_image_of_injOn, hsz]
      intro a ha b hb hab
      obtain ⟨A, _, rfl⟩ := mem_image.mp ha
      obtain ⟨B, _, rfl⟩ := mem_image.mp hb
      have ha_le : A.card ≤ n := by simpa using card_le_univ A
      have hb_le : B.card ≤ n := by simpa using card_le_univ B
      dsimp only at hab
      omega
    have hGm : ∀ k ∈ 𝒢.image Finset.card, r ≤ (𝒢.filter (fun A => A.card = k)).card := by
      intro k hk
      rw [hGimg] at hk
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
      obtain ⟨A, _, rfl⟩ := mem_image.mp hj
      have hle : A.card ≤ n := by simpa using card_le_univ A
      rw [card_filter_compl (by omega) ℱ, Nat.sub_sub_self hle]
      exact hmult A.card hj
    have h1G : 1 ∈ 𝒢.image Finset.card := by
      rw [hGimg]
      exact mem_image.mpr ⟨n - 1, hnm1, by omega⟩
    exact hno_one 𝒢 hGa hGs hGm h1G
  have hsub : ℱ.image Finset.card ⊆ Icc 2 (n - 2) := by
    intro k hk
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hk
    have hle : A.card ≤ n := by simpa using card_le_univ A
    have h0 : A.card ≠ 0 := fun h => hnot_zero (mem_image.mpr ⟨A, hA, h⟩)
    have h1 : A.card ≠ 1 := fun h => hnot_one (mem_image.mpr ⟨A, hA, h⟩)
    have hn1 : A.card ≠ n - 1 := fun h => hnot_nm1 (mem_image.mpr ⟨A, hA, h⟩)
    have hn0 : A.card ≠ n := fun h => hnot_n (mem_image.mpr ⟨A, hA, h⟩)
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  exact eq_of_subset_of_card_le hsub (by rw [hsz, Nat.card_Icc]; omega)

/-- **Proposition 1 (Lower Bound):** For every `r ≥ 11`, `n = 2 * r + 5` is NOT `r`-good. -/
theorem not_good_2r_plus_5 (r : ℕ) (hr : 11 ≤ r) : ¬ IsRGood r (2 * r + 5) := by
  set n := 2 * r + 5
  intro ⟨ℱ, hanti, hsz, hmult⟩
  have hlevels : ℱ.image Finset.card = Icc 2 (n - 2) :=
    level_reduction (by omega) (by omega) hanti hsz hmult
  let f : ℕ → ℕ := fun k => if 2 ≤ k ∧ k ≤ n - 2 then r else 0
  have hprof : ∀ k ≤ n, f k ≤ (ℱ.filter (fun A => A.card = k)).card := by
    intro k hk
    unfold f
    split_ifs with h
    · exact hmult k (hlevels ▸ mem_Icc.mpr h)
    · exact Nat.zero_le _
  have hbound : ∀ k ≤ n, shadowRec n f k ≤ n.choose k := dgh_necessary hanti hprof
  -- Step A: Claim shadowRec n f (r + 3) > (2 * r + 4).choose (r + 3)
  have hmid_gt : (2 * r + 4).choose (r + 3) < shadowRec n f (r + 3) := by
    suffices ¬ shadowRec n f (r + 3) ≤ (2 * r + 4).choose (r + 3) by omega
    intro hle
    -- Define profile g on Fin (2 * r + 4): r sets on levels {r + 3, ..., 2 * r + 3}
    let g : ℕ → ℕ := fun k => if r + 3 ≤ k ∧ k ≤ 2 * r + 3 then r else 0
    -- Notice shadowRec (2 * r + 4) g k = shadowRec n f k for all k ∈ {r + 3, ..., 2 * r + 3}!
    have hmatch : ∀ d, d ≤ r + 1 →
        shadowRec (2 * r + 4) g (2 * r + 4 - d) = shadowRec n f (2 * r + 4 - d) := by
      intro d
      induction d with
      | zero =>
        intro _
        rw [Nat.sub_zero, shadowRec_top, shadowRec_step n f (by omega), show 2 * r + 4 + 1 = n by omega, shadowRec_top]
        simp [f, g, n, lowerShadow_zero_left]
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        set k := 2 * r + 4 - (d + 1)
        have hk1 : k + 1 = 2 * r + 4 - d := by omega
        rw [shadowRec_step (2 * r + 4) g (by omega), shadowRec_step n f (by omega), hk1, hprev]
        have hfg : g k = f k := by
          dsimp only [f, g]
          rw [if_pos (by omega), if_pos (by omega)]
        rw [hfg]
    -- Show shadowRec (2 * r + 4) g k ≤ (2 * r + 4).choose k for all k ≤ 2 * r + 4!
    have hg_bound : ∀ k ≤ 2 * r + 4, shadowRec (2 * r + 4) g k ≤ (2 * r + 4).choose k := by
      -- First for k ≥ r + 3: if shadowRec (2*r+4) g k > (2*r+4).choose k, monotonicity propagates to r+3!
      have hge_mid : ∀ k, r + 3 ≤ k → k ≤ 2 * r + 4 →
          shadowRec (2 * r + 4) g k ≤ (2 * r + 4).choose k := by
        intro k hk1 hk2
        suffices ¬ (2 * r + 4).choose k < shadowRec (2 * r + 4) g k by omega
        intro hgt
        have hprop : ∀ t, t ≤ k - (r + 3) →
            (2 * r + 4).choose (k - t) < shadowRec (2 * r + 4) g (k - t) := by
          intro t
          induction t with
          | zero => intro _; simpa using hgt
          | succ t iht =>
            intro ht
            have hprev := iht (by omega)
            rw [shadowRec_step (2 * r + 4) g (by omega)]
            have hk_eq : k - (t + 1) + 1 = k - t := by omega
            rw [hk_eq]
            have hmono := lowerShadow_mono (k - t) (Nat.le_of_lt hprev)
            rw [lowerShadow_choose (by omega) (by omega)] at hmono
            have hgk : g (k - (t + 1)) = r := by dsimp only [g]; rw [if_pos (by omega)]
            rw [show k - t - 1 = k - (t + 1) by omega] at hmono
            rw [hgk]
            omega
        have hfin := hprop (k - (r + 3)) le_rfl
        rw [Nat.sub_sub_self hk1, show r + 3 = 2 * r + 4 - (r + 1) by omega, hmatch (r + 1) le_rfl] at hfin
        rw [show 2 * r + 4 - (r + 1) = r + 3 by omega] at hfin
        omega
      intro k hk
      rcases le_or_gt (r + 3) k with hge | hlt
      · exact hge_mid k hge hk
      · -- For k < r + 3, g k = 0, so downward induction from r + 3 preserves ≤ (2 * r + 4).choose k!
        have hdown_g : ∀ t, t ≤ r + 3 →
            shadowRec (2 * r + 4) g (r + 3 - t) ≤ (2 * r + 4).choose (r + 3 - t) := by
          intro t
          induction t with
          | zero => intro _; exact hge_mid (r + 3) le_rfl (by omega)
          | succ t iht =>
            intro ht
            have hprev := iht (by omega)
            rw [shadowRec_step (2 * r + 4) g (by omega)]
            have hgk : g (r + 3 - (t + 1)) = 0 := by dsimp only [g]; rw [if_neg (by omega)]
            rw [hgk, add_zero, show r + 3 - (t + 1) + 1 = r + 3 - t by omega]
            have hmono := lowerShadow_mono (r + 3 - t) hprev
            rw [lowerShadow_choose (by omega) (by omega), show r + 3 - t - 1 = r + 3 - (t + 1) by omega] at hmono
            exact hmono
        have := hdown_g (r + 3 - k) (by omega)
        rwa [Nat.sub_sub_self (by omega)] at this
    -- By dgh_sufficient, there exists an antichain 𝒢 in 2^[Fin (2*r+4)] with profile g!
    obtain ⟨𝒢, hGanti, hGprof⟩ := dgh_sufficient hg_bound
    -- Complement 𝒢 in Fin (2 * r + 4): gives antichain with r sets on each level {1, ..., r + 1}!
    let 𝒢c := 𝒢.image (fun A => univ \ A)
    have hGc_anti := antichain_compl hGanti
    let hprof_c : ℕ → ℕ := fun k => if 1 ≤ k ∧ k ≤ r + 1 then r else 0
    have hGc_prof : ∀ k ≤ 2 * r + 4, hprof_c k ≤ (𝒢c.filter (fun A => A.card = k)).card := by
      intro k hk
      unfold hprof_c
      split_ifs with h
      · rw [card_filter_compl hk 𝒢, hGprof (2 * r + 4 - k) (by omega)]
        dsimp only [g]
        rw [if_pos (by omega)]
      · exact Nat.zero_le _
    have hc_bound := dgh_necessary hGc_anti hGc_prof 1 (by omega)
    -- Show shadowRec (2 * r + 4) hprof_c j = aSeq r j for all 1 ≤ j ≤ r + 1!
    have hrec_eq : ∀ d, d ≤ r →
        shadowRec (2 * r + 4) hprof_c (r + 1 - d) = aSeq r (r + 1 - d) := by
      -- First: shadowRec (2*r+4) hprof_c k = 0 for all k > r + 1
      have hzero : ∀ t, t ≤ r + 2 → shadowRec (2 * r + 4) hprof_c (2 * r + 4 - t) = 0 := by
        intro t
        induction t with
        | zero => intro _; rw [Nat.sub_zero, shadowRec_top]; simp [hprof_c]; omega
        | succ t iht =>
          intro ht
          rw [shadowRec_step (2 * r + 4) hprof_c (by omega)]
          rw [show 2 * r + 4 - (t + 1) + 1 = 2 * r + 4 - t by omega, iht (by omega), lowerShadow_zero_left]
          simp [hprof_c]; omega
      intro d
      induction d with
      | zero =>
        intro _
        rw [Nat.sub_zero, shadowRec_step (2 * r + 4) hprof_c (by omega)]
        have htop : shadowRec (2 * r + 4) hprof_c (r + 2) = 0 := by
          have := hzero (r + 2) le_rfl; rwa [show 2 * r + 4 - (r + 2) = r + 2 by omega] at this
        rw [htop, lowerShadow_zero_left]
        simp [hprof_c, aSeq, iterShadow]
      | succ d ih =>
        intro hd
        rw [shadowRec_step (2 * r + 4) hprof_c (by omega), aSeq_step r (r + 1 - (d + 1)) (by omega)]
        rw [show r + 1 - (d + 1) + 1 = r + 1 - d by omega, ih (by omega)]
        simp [hprof_c]; omega
    have ha1_eq := hrec_eq r le_rfl
    rw [show r + 1 - r = 1 by omega] at ha1_eq
    rw [ha1_eq, Nat.choose_one_right] at hc_bound
    have ha1_ge := aSeq_one_ge r hr
    omega
  -- Step B: Downward induction from k = r + 2 to k = 2:
  -- shadowRec n f k ≥ (2 * r + 4).choose k + aSeq r (k - 1)
  have hdown : ∀ d, d ≤ r →
      let k := r + 2 - d
      (2 * r + 4).choose k + aSeq r (k - 1) ≤ shadowRec n f k := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero, show r + 2 - 1 = r + 1 by omega]
      rw [shadowRec_step n f (by omega), show r + 2 + 1 = r + 3 by omega]
      have hmono := lowerShadow_mono (r + 3) (Nat.le_of_lt hmid_gt)
      rw [lowerShadow_choose (by omega) (by omega), show r + 3 - 1 = r + 2 by omega] at hmono
      have hfr : f (r + 2) = r := by simp [f, n]; omega
      rw [hfr, show aSeq r (r + 1) = r by simp [aSeq, iterShadow]]
      omega
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      set k := r + 2 - (d + 1)
      have hk1 : k + 1 = r + 2 - d := by omega
      dsimp only at hprev ⊢
      rw [← hk1, Nat.add_sub_cancel] at hprev
      rw [shadowRec_step n f (by omega), aSeq_step r (k - 1) (by omega), show k - 1 + 1 = k by omega]
      have hfk : f k = r := by simp [f, n]; omega
      rw [hfk]
      rcases lt_or_ge (aSeq r k) ((2 * r + 4).choose k) with hlt | hge
      · have hmono := lowerShadow_mono (k + 1) hprev
        rw [lowerShadow_add_choose (by omega) (by omega) (by simpa using hlt)] at hmono
        simp only [Nat.add_sub_cancel] at hmono
        omega
      · -- If aSeq r k ≥ (2*r+4).choose k, then shadowRec n f (k+1) ≥ (2*r+5).choose (k+1), contradiction!
        exfalso
        have hsum : (2 * r + 4).choose (k + 1) + (2 * r + 4).choose k = n.choose (k + 1) := by
          conv_rhs => rw [show n = (2 * r + 4) + 1 by omega, choose_add_one_add_one]
          omega
        have hge_n : n.choose (k + 1) ≤ shadowRec n f (k + 1) := by omega
        have hmono := lowerShadow_mono (k + 1) hge_n
        rw [lowerShadow_choose (by omega) (by omega), Nat.add_sub_cancel] at hmono
        have hbk := hbound k (by omega)
        rw [shadowRec_step n f (by omega), hfk] at hbk
        omega
  have h2 := hdown r le_rfl
  simp only [show r + 2 - r = 2 by omega, show 2 - 1 = 1 by omega] at h2
  have ha1 := aSeq_one_ge r hr
  have hb2 := hbound 2 (by omega)
  have hch2 : n.choose 2 = (2 * r + 4).choose 2 + (2 * r + 4) := by
    rw [show n = (2 * r + 4) + 1 by omega, choose_add_one_add_one, Nat.choose_one_right, add_comm]
  omega

end Erdos776
