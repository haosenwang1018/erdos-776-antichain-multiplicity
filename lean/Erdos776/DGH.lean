import Erdos776.Cascade

attribute [-instance] instDecidableEqFin

open Finset Nat
open scoped FinsetFamily

namespace Erdos776

/-! ## 2. Bridge between `lowerShadow` and `Finset.Colex.IsInitSeg` + Daykin–Godfrey–Hilton -/

/-- For any `m ≤ n.choose k`, there exists a colex initial segment of `k`-subsets of `Fin n` of size `m`. -/
lemma exists_isInitSeg_card (n k m : ℕ) (hm : m ≤ n.choose k) :
    ∃ 𝒞 : Finset (Finset (Fin n)), Colex.IsInitSeg 𝒞 k ∧ 𝒞.card = m := by
  classical
  let U : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard k
  have hUcard : U.card = n.choose k := by simp [U]
  let Uc : Finset (Colex (Fin n)) := U.image Colex.toColex
  have hUccard : Uc.card = n.choose k := by
    rw [card_image_of_injective _ (fun _ _ h => by simpa using h), hUcard]
  let L : List (Colex (Fin n)) := Uc.sort (· ≤ ·)
  have hLlen : L.length = n.choose k := by
    rw [Finset.length_sort, hUccard]
  have hLnodup : L.Nodup := Uc.sort_nodup (· ≤ ·)
  have hLsorted : L.Pairwise (· ≤ ·) := Uc.sort_sorted (· ≤ ·)
  let 𝒞c : Finset (Colex (Fin n)) := (L.take m).toFinset
  have htake_nodup : (L.take m).Nodup := hLnodup.sublist (List.take_sublist m L)
  have h𝒞ccard : 𝒞c.card = m := by
    rw [List.toFinset_card_of_nodup htake_nodup, List.length_take, hLlen, Nat.min_eq_left hm]
  let 𝒞 : Finset (Finset (Fin n)) := 𝒞c.image Colex.ofColex
  have h𝒞card : 𝒞.card = m := by
    rw [card_image_of_injective _ (fun _ _ h => by simpa using h), h𝒞ccard]
  refine ⟨𝒞, ⟨?_, ?_⟩, h𝒞card⟩
  · intro A hA
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hA
    have hcmem : c ∈ L := List.mem_of_mem_take (List.mem_toFinset.mp hc)
    have hcUc : c ∈ Uc := (Finset.mem_sort (· ≤ ·)).mp hcmem
    obtain ⟨B, hBU, rfl⟩ := mem_image.mp hcUc
    exact (mem_powersetCard.mp hBU).2
  · intro A B hA ⟨hBA, hBk⟩
    obtain ⟨cA, hcA, hAeq⟩ := mem_image.mp hA
    have hcAeq : cA = Colex.toColex A := by rw [← hAeq]
    subst hcAeq
    have hAtake : Colex.toColex A ∈ L.take m := List.mem_toFinset.mp hcA
    have hBU : B ∈ U := mem_powersetCard.mpr ⟨subset_univ B, hBk⟩
    have hBUc : Colex.toColex B ∈ Uc := mem_image_of_mem _ hBU
    have hBL : Colex.toColex B ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hBUc
    rw [List.mem_iff_getElem] at hAtake hBL
    obtain ⟨i, hi, hLi⟩ := hAtake
    obtain ⟨j, hj, hLj⟩ := hBL
    rw [List.getElem_take] at hLi
    have hi_lt_m : i < m := by
      rw [List.length_take] at hi; exact lt_of_lt_of_le hi (Nat.min_le_left _ _)
    have hi_lt_L : i < L.length := by omega
    have hj_lt_i : j < i := by
      rcases lt_or_ge j i with hlt | hge
      · exact hlt
      · exfalso
        rcases eq_or_lt_of_le hge with rfl | hlt'
        · rw [hLi] at hLj; exact (lt_irrefl _) (hLj ▸ hBA)
        · have hle := List.pairwise_iff_getElem.mp hLsorted i j hi_lt_L hj hlt'
          rw [hLi, hLj] at hle
          exact not_lt_of_ge hle hBA
    have hBtake : Colex.toColex B ∈ 𝒞c := by
      rw [List.mem_toFinset, List.mem_iff_getElem]
      refine ⟨j, ?_, ?_⟩
      · rw [List.length_take]; omega
      · rw [List.getElem_take]; exact hLj
    exact mem_image.mpr ⟨Colex.toColex B, hBtake, rfl⟩

/-- Exact shadow size of any colex initial segment `𝒞` of `k`-subsets of `Fin n` equals `lowerShadow 𝒞.card k`.
We prove this by induction on `n`, splitting on membership of `Fin.last n`. -/
lemma card_shadow_isInitSeg {n k : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞 : Colex.IsInitSeg 𝒞 k) :
    (∂ 𝒞).card = lowerShadow 𝒞.card k := by
  classical
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      rw [lowerShadow_zero_right, Finset.card_eq_zero, eq_empty_iff_forall_notMem]
      intro t ht
      obtain ⟨_, _, a, _, _⟩ := mem_shadow_iff.mp ht
      exact Fin.elim0 a
    | succ k' =>
      have h𝒞e : 𝒞 = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro s hs
        have : s.card = k' + 1 := h𝒞.1 hs
        have hsub : s.card ≤ 0 := by simpa using Finset.card_le_univ s
        omega
      subst h𝒞e
      simp [lowerShadow_zero_left]
  | succ n ih =>
    cases k with
    | zero =>
      rw [lowerShadow_zero_right, Finset.card_eq_zero, eq_empty_iff_forall_notMem]
      intro t ht
      rw [mem_shadow_iff] at ht
      obtain ⟨s, hs, a, ha, rfl⟩ := ht
      have hs0 : s.card = 0 := h𝒞.1 hs
      rw [Finset.card_eq_zero] at hs0
      subst hs0
      exact notMem_empty a ha
    | succ k' =>
      -- Map Fin n into Fin (n + 1) via Fin.castSucc
      let emb : Fin n ↪ Fin (n + 1) := Fin.castSuccEmb
      let lift : Finset (Fin n) → Finset (Fin (n + 1)) := fun A => A.map emb
      have lift_inj : Function.Injective lift := Finset.map_injective emb
      -- Partition 𝒞 into sets avoiding Fin.last n and sets containing Fin.last n
      let 𝒞₀ : Finset (Finset (Fin (n + 1))) := 𝒞.filter (fun A => Fin.last n ∉ A)
      let 𝒞₁ : Finset (Finset (Fin (n + 1))) := 𝒞.filter (fun A => Fin.last n ∈ A)
      have h𝒞_union : 𝒞₀ ∪ 𝒞₁ = 𝒞 := by
        simpa [𝒞₀, 𝒞₁, not_not] using filter_union_filter_neg_eq (fun A => Fin.last n ∉ A) 𝒞
      have h𝒞_disj : Disjoint 𝒞₀ 𝒞₁ := by
        rw [disjoint_left]; intro A h0 h1
        exact (mem_filter.mp h0).2 (mem_filter.mp h1).2
      have h𝒞_card : 𝒞.card = 𝒞₀.card + 𝒞₁.card := by
        rw [← card_union_of_disjoint h𝒞_disj, h𝒞_union]
      -- Pull back 𝒞₀ and 𝒞₁ to Fin n
      let drop (A : Finset (Fin (n + 1))) : Finset (Fin n) :=
        (A.erase (Fin.last n)).preimage emb.1 (emb.2.injOn)
      let 𝒜₀ : Finset (Finset (Fin n)) := 𝒞₀.image drop
      let 𝒜₁ : Finset (Finset (Fin n)) := 𝒞₁.image drop
      have hdrop_lift0 : ∀ A ∈ 𝒞₀, lift (drop A) = A := by
        intro A hA
        have hnot : Fin.last n ∉ A := (mem_filter.mp hA).2
        ext x
        simp only [lift, drop, mem_map, mem_preimage, mem_erase, emb, Fin.castSuccEmb_apply]
        constructor
        · rintro ⟨y, ⟨_, hy⟩, rfl⟩; exact hy
        · intro hx
          have hne : x ≠ Fin.last n := fun heq => hnot (heq ▸ hx)
          exact ⟨x.castPred hne, ⟨Fin.castSucc_ne_last _, by simpa using hx⟩, by simp⟩
      have hdrop_lift1 : ∀ A ∈ 𝒞₁, insert (Fin.last n) (lift (drop A)) = A := by
        intro A hA
        have hmem : Fin.last n ∈ A := (mem_filter.mp hA).2
        ext x
        simp only [lift, drop, mem_insert, mem_map, mem_preimage, mem_erase, emb, Fin.castSuccEmb_apply]
        constructor
        · rintro (rfl | ⟨y, ⟨_, hy⟩, rfl⟩)
          · exact hmem
          · exact hy
        · intro hx
          by_cases hne : x = Fin.last n
          · exact Or.inl hne
          · exact Or.inr ⟨x.castPred hne, ⟨Fin.castSucc_ne_last _, by simpa using hx⟩, by simp⟩
      have h𝒜₀_card : 𝒜₀.card = 𝒞₀.card := by
        rw [Finset.card_image_of_injOn]
        intro A hA B hB hab
        rw [← hdrop_lift0 A hA, ← hdrop_lift0 B hB, hab]
      have h𝒜₁_card : 𝒜₁.card = 𝒞₁.card := by
        rw [Finset.card_image_of_injOn]
        intro A hA B hB hab
        rw [← hdrop_lift1 A hA, ← hdrop_lift1 B hB, hab]
      -- Helper: toColex comparison for Fin.last n
      have hcolex_last : ∀ (X Y : Finset (Fin (n + 1))),
          Fin.last n ∉ X → Fin.last n ∈ Y → Colex.toColex X < Colex.toColex Y := by
        intro X Y hX hY
        rw [Colex.toColex_lt_toColex]
        exact ⟨fun h => hX (h ▸ hY), fun a _ _ => ⟨Fin.last n, hY, hX, Fin.le_last a⟩⟩
      have hcolex_lift : ∀ (X Y : Finset (Fin n)),
          Colex.toColex X < Colex.toColex Y ↔ Colex.toColex (lift X) < Colex.toColex (lift Y) := by
        intro X Y
        have hsm : StrictMono (Fin.castSucc : Fin n → Fin (n + 1)) := fun _ _ h => h
        simpa [lift, Finset.map_eq_image, emb] using
          (Colex.toColex_image_lt_toColex_image (s := X) (t := Y) hsm).symm
      have hcolex_insert_last : ∀ (X Y : Finset (Fin n)),
          Colex.toColex X < Colex.toColex Y ↔
          Colex.toColex (insert (Fin.last n) (lift X)) < Colex.toColex (insert (Fin.last n) (lift Y)) := by
        intro X Y
        rw [hcolex_lift X Y]
        simp only [Colex.toColex_lt_toColex, mem_insert]
        have hnotX : Fin.last n ∉ lift X := by simp [lift, emb, Fin.castSucc_ne_last]
        have hnotY : Fin.last n ∉ lift Y := by simp [lift, emb, Fin.castSucc_ne_last]
        constructor
        · rintro ⟨hne, hall⟩
          refine ⟨fun heq => hne ?_, fun a haX haY => ?_⟩
          · have := congrArg (fun S => S.erase (Fin.last n)) heq
            simpa [erase_insert hnotX, erase_insert hnotY] using this
          · have ha_ne : a ≠ Fin.last n := fun h => haY (Or.inl h)
            obtain ⟨b, hbY, hbX, hab⟩ := hall (haX.resolve_left ha_ne) (fun h => haY (Or.inr h))
            have hb_ne : b ≠ Fin.last n := fun h => hnotY (h ▸ hbY)
            exact ⟨b, Or.inr hbY, fun h => h.elim hb_ne hbX, hab⟩
        · rintro ⟨hne, hall⟩
          refine ⟨fun heq => hne (by rw [heq]), fun a haX haY => ?_⟩
          have ha_ne : a ≠ Fin.last n := fun h => hnotX (h ▸ haX)
          obtain ⟨b, hbY, hbX, hab⟩ := hall (Or.inr haX) (fun h => h.elim ha_ne haY)
          have hb_ne : b ≠ Fin.last n := fun h => hbX (Or.inl h)
          exact ⟨b, hbY.resolve_left hb_ne, fun h => hbX (Or.inr h), hab⟩
      -- Case split on whether 𝒞₁ is empty!
      rcases 𝒞₁.eq_empty_or_nonempty with h𝒞₁e | h𝒞₁ne
      · -- Case 1: 𝒞₁ = ∅, so 𝒞 = 𝒞₀ lives inside Fin n!
        have h𝒞eq : 𝒞 = 𝒞₀ := by rw [← h𝒞_union, h𝒞₁e, union_empty]
        have h𝒜₀_seg : Colex.IsInitSeg 𝒜₀ (k' + 1) := by
          refine ⟨?_, ?_⟩
          · intro X hX
            obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
            have hAcard : A.card = k' + 1 := h𝒞.1 (mem_filter.mp hA).1
            rw [← hdrop_lift0 A hA, card_map] at hAcard
            exact hAcard
          · intro X Y hX ⟨hYX, hYcard⟩
            obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
            have hA𝒞 : A ∈ 𝒞 := (mem_filter.mp hA).1
            have hlt : Colex.toColex (lift Y) < Colex.toColex A := by
              rw [← hdrop_lift0 A hA]; exact (hcolex_lift Y (drop A)).mp hYX
            have hliftY_card : (lift Y).card = k' + 1 := by rw [card_map]; exact hYcard
            have hliftY_mem : lift Y ∈ 𝒞 := h𝒞.2 hA𝒞 ⟨hlt, hliftY_card⟩
            have hliftY_not : Fin.last n ∉ lift Y := by
              simp [lift, emb, Fin.castSucc_ne_last]
            have hliftY_𝒞₀ : lift Y ∈ 𝒞₀ := mem_filter.mpr ⟨hliftY_mem, hliftY_not⟩
            have hdropY : drop (lift Y) = Y := by
              apply lift_inj; exact hdrop_lift0 (lift Y) hliftY_𝒞₀
            rw [← hdropY]
            exact mem_image_of_mem drop hliftY_𝒞₀
        -- Shadow of 𝒞 is image of shadow of 𝒜₀ under lift
        have hshad : ∂ 𝒞 = (∂ 𝒜₀).image lift := by
          ext T
          simp only [mem_shadow_iff, mem_image]
          constructor
          · rintro ⟨S, hS, a, ha, rfl⟩
            rw [h𝒞eq] at hS
            have hnot : Fin.last n ∉ S := (mem_filter.mp hS).2
            have ha_ne : a ≠ Fin.last n := fun heq => hnot (heq ▸ ha)
            refine ⟨(drop S).erase (a.castPred ha_ne), ?_, ?_⟩
            · refine ⟨drop S, mem_image_of_mem drop hS, a.castPred ha_ne, ?_, rfl⟩
              simp [drop, emb, ha, ha_ne]
            · conv_rhs => rw [← hdrop_lift0 S hS]
              ext x
              simp only [lift, mem_map, mem_erase, emb, Fin.castSuccEmb_apply]
              constructor
              · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
                refine ⟨fun h => hy1 ?_, ⟨y, hy2, rfl⟩⟩
                exact Fin.castSucc_injective n (by simpa using h)
              · rintro ⟨hx1, ⟨y, hy2, rfl⟩⟩
                exact ⟨y, ⟨fun h => hx1 (by simp [h]), hy2⟩, rfl⟩
          · rintro ⟨U, ⟨V, hV, b, hb, rfl⟩, rfl⟩
            obtain ⟨S, hS, rfl⟩ := mem_image.mp hV
            refine ⟨S, h𝒞eq ▸ hS, emb b, ?_, ?_⟩
            · rw [← hdrop_lift0 S hS]; exact mem_map_of_mem emb hb
            · conv_lhs => rw [← hdrop_lift0 S hS]
              ext x
              simp only [lift, mem_map, mem_erase, emb, Fin.castSuccEmb_apply]
              constructor
              · rintro ⟨hx1, ⟨y, hy2, rfl⟩⟩
                exact ⟨y, ⟨fun h => hx1 (by rw [h]), hy2⟩, rfl⟩
              · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
                exact ⟨fun h => hy1 (Fin.castSucc_injective n h), ⟨y, hy2, rfl⟩⟩
        rw [hshad, card_image_of_injective _ lift_inj, ih h𝒜₀_seg, h𝒜₀_card, h𝒞eq]
      · -- Case 2: 𝒞₁ ≠ ∅! Then 𝒞₀ = ALL k-subsets of Fin n, and 𝒜₁ is an initSeg of k'-subsets of Fin n!
        obtain ⟨B₁, hB₁⟩ := h𝒞₁ne
        have hB₁𝒞 : B₁ ∈ 𝒞 := (mem_filter.mp hB₁).1
        have hB₁last : Fin.last n ∈ B₁ := (mem_filter.mp hB₁).2
        have h𝒞₀_full : 𝒞₀ = ((univ : Finset (Fin n)).powersetCard (k' + 1)).image lift := by
          ext A
          simp only [𝒞₀, mem_filter, mem_image, mem_powersetCard, subset_univ, true_and]
          constructor
          · rintro ⟨hA𝒞, hAnot⟩
            refine ⟨drop A, ?_, hdrop_lift0 A (mem_filter.mpr ⟨hA𝒞, hAnot⟩)⟩
            have hAc : A.card = k' + 1 := h𝒞.1 hA𝒞
            rw [← hdrop_lift0 A (mem_filter.mpr ⟨hA𝒞, hAnot⟩), card_map] at hAc
            exact hAc
          · rintro ⟨X, hXc, rfl⟩
            have hnot : Fin.last n ∉ lift X := by simp [lift, emb, Fin.castSucc_ne_last]
            have hlt : Colex.toColex (lift X) < Colex.toColex B₁ := hcolex_last _ _ hnot hB₁last
            exact ⟨h𝒞.2 hB₁𝒞 ⟨hlt, by rw [card_map]; exact hXc⟩, hnot⟩
        have h𝒞₀_card : 𝒞₀.card = n.choose (k' + 1) := by
          rw [h𝒞₀_full, card_image_of_injective _ lift_inj, card_powersetCard, Finset.card_univ, Fintype.card_fin]
        have h𝒜₁_seg : Colex.IsInitSeg 𝒜₁ k' := by
          refine ⟨?_, ?_⟩
          · intro X hX
            obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
            have hAc : A.card = k' + 1 := h𝒞.1 (mem_filter.mp hA).1
            rw [← hdrop_lift1 A hA, card_insert_of_notMem (by simp [lift, emb, Fin.castSucc_ne_last]),
                card_map] at hAc
            omega
          · intro X Y hX ⟨hYX, hYc⟩
            obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
            have hA𝒞 : A ∈ 𝒞 := (mem_filter.mp hA).1
            have hlt : Colex.toColex (insert (Fin.last n) (lift Y)) < Colex.toColex A := by
              rw [← hdrop_lift1 A hA]; exact (hcolex_insert_last Y (drop A)).mp hYX
            have hins_card : (insert (Fin.last n) (lift Y)).card = k' + 1 := by
              rw [card_insert_of_notMem (by simp [lift, emb, Fin.castSucc_ne_last]), card_map, hYc]
            have hins_mem : insert (Fin.last n) (lift Y) ∈ 𝒞 := h𝒞.2 hA𝒞 ⟨hlt, hins_card⟩
            have hins_𝒞₁ : insert (Fin.last n) (lift Y) ∈ 𝒞₁ :=
              mem_filter.mpr ⟨hins_mem, mem_insert_self _ _⟩
            have hdropY : drop (insert (Fin.last n) (lift Y)) = Y := by
              have h1 := hdrop_lift1 _ hins_𝒞₁
              apply lift_inj
              have hnot1 : Fin.last n ∉ lift (drop (insert (Fin.last n) (lift Y))) := by
                simp [lift, emb, Fin.castSucc_ne_last]
              have hnot2 : Fin.last n ∉ lift Y := by simp [lift, emb, Fin.castSucc_ne_last]
              have := congrArg (fun S => S.erase (Fin.last n)) h1
              simpa [erase_insert hnot1, erase_insert hnot2] using this
            rw [← hdropY]
            exact mem_image_of_mem drop hins_𝒞₁
        -- Shadow ∂ 𝒞 = (all k'-subsets of Fin n, lifted) ∪ {insert (Fin.last n) (lift T) | T ∈ ∂ 𝒜₁}
        let S₀ : Finset (Finset (Fin (n + 1))) := ((univ : Finset (Fin n)).powersetCard k').image lift
        let S₁ : Finset (Finset (Fin (n + 1))) := (∂ 𝒜₁).image (fun T => insert (Fin.last n) (lift T))
        have hS_disj : Disjoint S₀ S₁ := by
          rw [disjoint_left]
          intro A h0 h1
          obtain ⟨X, _, rfl⟩ := mem_image.mp h0
          obtain ⟨Y, _, hY⟩ := mem_image.mp h1
          have hmem : Fin.last n ∈ lift X := hY ▸ mem_insert_self _ _
          simp [lift, emb, Fin.castSucc_ne_last] at hmem
        have hshad_eq : ∂ 𝒞 = S₀ ∪ S₁ := by
          ext T
          simp only [mem_shadow_iff, mem_union, S₀, S₁, mem_image, mem_powersetCard, subset_univ, true_and]
          constructor
          · rintro ⟨S, hS, a, ha, rfl⟩
            have hSc : S.card = k' + 1 := h𝒞.1 hS
            by_cases hlast : Fin.last n ∈ S.erase a
            · -- Then Fin.last n ∈ S and a ≠ Fin.last n, so S ∈ 𝒞₁!
              right
              have ha_ne : a ≠ Fin.last n := (mem_erase.mp hlast).1.symm
              have hSlast : Fin.last n ∈ S := (mem_erase.mp hlast).2
              have hS𝒞₁ : S ∈ 𝒞₁ := mem_filter.mpr ⟨hS, hSlast⟩
              refine ⟨(drop S).erase (a.castPred ha_ne), ?_, ?_⟩
              · refine ⟨drop S, mem_image_of_mem drop hS𝒞₁, a.castPred ha_ne, ?_, rfl⟩
                simp [drop, emb, ha, ha_ne]
              · conv_rhs => rw [← hdrop_lift1 S hS𝒞₁]
                ext x
                simp only [mem_insert, lift, mem_map, mem_erase, emb, Fin.castSuccEmb_apply]
                constructor
                · rintro (rfl | ⟨y, ⟨hy1, hy2⟩, rfl⟩)
                  · exact ⟨ha_ne.symm, Or.inl rfl⟩
                  · exact ⟨fun h => hy1 (Fin.castSucc_injective n (by simpa using h)), Or.inr ⟨y, hy2, rfl⟩⟩
                · rintro ⟨hx1, rfl | ⟨y, hy2, rfl⟩⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨y, ⟨fun h => hx1 (by simp [h]), hy2⟩, rfl⟩
            · -- Fin.last n ∉ S.erase a, so S.erase a is a k'-subset of Fin n!
              left
              have hcard_er : (S.erase a).card = k' := by
                rw [card_erase_of_mem ha, hSc]; omega
              refine ⟨drop (S.erase a), ?_, ?_⟩
              · have hlift_er : lift (drop (S.erase a)) = S.erase a := by
                  ext x
                  simp only [lift, drop, mem_map, mem_preimage, mem_erase, emb, Fin.castSuccEmb_apply]
                  constructor
                  · rintro ⟨y, ⟨_, hy1, hy2⟩, rfl⟩; exact ⟨hy1, hy2⟩
                  · intro ⟨hx1, hx2⟩
                    have hne : x ≠ Fin.last n := fun heq => hlast (heq ▸ mem_erase.mpr ⟨hx1, hx2⟩)
                    exact ⟨x.castPred hne, ⟨Fin.castSucc_ne_last _, by simpa using hx1, by simpa using hx2⟩, by simp⟩
                rw [← hlift_er, card_map] at hcard_er
                exact hcard_er
              · ext x
                simp only [lift, drop, mem_map, mem_preimage, mem_erase, emb, Fin.castSuccEmb_apply]
                constructor
                · rintro ⟨y, ⟨_, hy1, hy2⟩, rfl⟩; exact ⟨hy1, hy2⟩
                · intro ⟨hx1, hx2⟩
                  have hne : x ≠ Fin.last n := fun heq => hlast (heq ▸ mem_erase.mpr ⟨hx1, hx2⟩)
                  exact ⟨x.castPred hne, ⟨Fin.castSucc_ne_last _, by simpa using hx1, by simpa using hx2⟩, by simp⟩
          · rintro (⟨X, hXc, rfl⟩ | ⟨Y, hY, rfl⟩)
            · -- Every k'-subset X of Fin n is in ∂ 𝒞!
              -- Wait: if k' < n, pick y ∉ X, then insert y X ∈ 𝒞₀!
              -- If k' = n, then X = univ (Fin n), and B₁ ∈ 𝒞₁ has card n+1 so B₁ = univ (Fin (n+1)), erase Fin.last n gives lift X!
              by_cases hkn : k' < n
              · have hne : (univ \ X).Nonempty := by
                  rw [nonempty_iff_ne_empty]
                  intro he
                  have hsub : (univ : Finset (Fin n)) ⊆ X := sdiff_eq_empty_iff_subset.mp he
                  have := card_le_card hsub
                  rw [Finset.card_univ, Fintype.card_fin, hXc] at this; omega
                obtain ⟨y, hy⟩ := hne
                have hyX : y ∉ X := (mem_sdiff.mp hy).2
                have hins_mem : lift (insert y X) ∈ 𝒞₀ := by
                  rw [h𝒞₀_full]
                  exact mem_image_of_mem lift (mem_powersetCard.mpr ⟨subset_univ _, by rw [card_insert_of_notMem hyX, hXc]⟩)
                refine ⟨lift (insert y X), (mem_filter.mp hins_mem).1, emb y, ?_, ?_⟩
                · exact mem_map_of_mem emb (mem_insert_self y X)
                · dsimp only [lift]; rw [map_insert, erase_insert (by simp [emb, hyX])]
              · have hkn_eq : k' = n := by
                  have := card_le_univ X; rw [Fintype.card_fin, hXc] at this; omega
                refine ⟨B₁, hB₁𝒞, Fin.last n, hB₁last, ?_⟩
                have hB₁_card : B₁.card = n + 1 := by rw [h𝒞.1 hB₁𝒞, hkn_eq]
                have hB₁_univ : B₁ = univ := eq_univ_of_card B₁ (by rw [Fintype.card_fin, hB₁_card])
                have hX_univ : X = univ := eq_univ_of_card X (by rw [Fintype.card_fin, hXc, hkn_eq])
                subst hB₁_univ; subst hX_univ
                ext x
                simp only [lift, mem_map, mem_univ, true_and, mem_erase, and_true, emb, Fin.castSuccEmb_apply]
                constructor
                · intro hx; exact ⟨x.castPred hx, by simp⟩
                · rintro ⟨y, rfl⟩; exact Fin.castSucc_ne_last y
            · -- Y ∈ ∂ 𝒜₁ => insert (Fin.last n) (lift Y) ∈ ∂ 𝒞
              obtain ⟨V, hV, b, hb, rfl⟩ := hY
              obtain ⟨S, hS, rfl⟩ := mem_image.mp hV
              refine ⟨S, (mem_filter.mp hS).1, emb b, ?_, ?_⟩
              · rw [← hdrop_lift1 S hS]
                exact mem_insert_of_mem (mem_map_of_mem emb hb)
              · conv_lhs => rw [← hdrop_lift1 S hS]
                ext x
                simp only [mem_insert, lift, mem_map, mem_erase, emb, Fin.castSuccEmb_apply]
                constructor
                · rintro ⟨hx1, rfl | ⟨y, hy2, rfl⟩⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨y, ⟨fun h => hx1 (by rw [h]), hy2⟩, rfl⟩
                · rintro (rfl | ⟨y, ⟨hy1, hy2⟩, rfl⟩)
                  · exact ⟨(Fin.castSucc_ne_last b).symm, Or.inl rfl⟩
                  · exact ⟨fun h => hy1 (Fin.castSucc_injective n h), Or.inr ⟨y, hy2, rfl⟩⟩
        have hS₀_card : S₀.card = n.choose k' := by
          rw [card_image_of_injective _ lift_inj, card_powersetCard, Finset.card_univ, Fintype.card_fin]
        have hins_inj : Function.Injective (fun T : Finset (Fin n) => insert (Fin.last n) (lift T)) := by
          intro X Y hxy
          apply lift_inj
          have h1 : Fin.last n ∉ lift X := by simp [lift, emb, Fin.castSucc_ne_last]
          have h2 : Fin.last n ∉ lift Y := by simp [lift, emb, Fin.castSucc_ne_last]
          have := congrArg (fun S => S.erase (Fin.last n)) hxy
          simpa [erase_insert h1, erase_insert h2] using this
        have hS₁_card : S₁.card = lowerShadow 𝒜₁.card k' := by
          rw [card_image_of_injective _ hins_inj, ih h𝒜₁_seg]
        rw [hshad_eq, card_union_of_disjoint hS_disj, hS₀_card, hS₁_card, h𝒞_card, h𝒞₀_card, ← h𝒜₁_card]
        -- Now check: lowerShadow (n.choose (k'+1) + 𝒜₁.card) (k'+1) = n.choose k' + lowerShadow 𝒜₁.card k'!
        have h𝒜₁_le : 𝒜₁.card ≤ n.choose k' := by
          have hsub : 𝒜₁ ⊆ (univ : Finset (Fin n)).powersetCard k' := fun X hX =>
            mem_powersetCard.mpr ⟨subset_univ X, h𝒜₁_seg.1 hX⟩
          simpa using card_le_card hsub
        rcases eq_or_lt_of_le h𝒜₁_le with heq | hlt
        · rw [heq]
          have hsum : n.choose (k' + 1) + n.choose k' = (n + 1).choose (k' + 1) := by
            rw [choose_add_one_add_one, add_comm]
          rw [hsum]
          rcases lt_or_ge n k' with hnk | hnk
          · have h1 : n.choose k' = 0 := Nat.choose_eq_zero_of_lt hnk
            have h2 : (n + 1).choose (k' + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
            rw [h1, h2, lowerShadow_zero_left, lowerShadow_zero_left]
          · rcases Nat.eq_zero_or_pos k' with rfl | hk'pos
            · rw [lowerShadow_zero_right, lowerShadow_choose (by omega) (by omega)]; simp
            · rw [lowerShadow_choose hk'pos hnk, lowerShadow_choose (by omega) (by omega)]
              have hk'eq : k' = (k' - 1) + 1 := by omega
              conv_rhs => rw [Nat.add_sub_cancel, hk'eq, choose_add_one_add_one]
              rw [← hk'eq, add_comm]
        · have hkn : k' + 1 ≤ n := by
            rcases le_or_gt (k' + 1) n with hle | hlt_n
            · exact hle
            · exfalso
              have h1 : 𝒞₁.card ≥ 1 := Finset.card_pos.mpr ⟨B₁, hB₁⟩
              have hkn_le : k' ≤ n := by
                have := card_le_univ B₁; rw [Fintype.card_fin, h𝒞.1 hB₁𝒞] at this; omega
              have hkeq : k' = n := by omega
              subst hkeq
              rw [Nat.choose_self] at hlt
              omega
          exact (lowerShadow_add_choose (by omega) hkn (by simpa using hlt)).symm

/-! ## 3. Daykin–Godfrey–Hilton Theorem (both directions) -/

/-- Downward shadow recurrence for a profile `f : ℕ → ℕ` on `2^[Fin n]`:
`shadowRec n f k` is `s_k`, defined by `s_n = f n` and `s_k = ∂_k(s_{k+1}) + f k`. -/
def shadowRecAux (n : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f n
  | d + 1 => lowerShadow (shadowRecAux n f d) (n - d) + f (n - (d + 1))

def shadowRec (n : ℕ) (f : ℕ → ℕ) (k : ℕ) : ℕ := shadowRecAux n f (n - k)

lemma shadowRec_top (n : ℕ) (f : ℕ → ℕ) : shadowRec n f n = f n := by
  simp [shadowRec, shadowRecAux]

lemma shadowRec_step (n : ℕ) (f : ℕ → ℕ) {k : ℕ} (hk : k < n) :
    shadowRec n f k = lowerShadow (shadowRec n f (k + 1)) (k + 1) + f k := by
  unfold shadowRec
  have h1 : n - k = (n - (k + 1)) + 1 := by omega
  have h2 : n - (n - (k + 1)) = k + 1 := by omega
  have h3 : n - ((n - (k + 1)) + 1) = k := by omega
  rw [h1, shadowRecAux, h2, h3]

/-- **Daykin–Godfrey–Hilton (Necessity):**
If `ℱ ⊆ 2^[Fin n]` is an antichain with at least `f k` sets of size `k` for each `k ≤ n`,
then `shadowRec n f k ≤ n.choose k` for every `k ≤ n`. -/
theorem dgh_necessary {n : ℕ} {f : ℕ → ℕ} {ℱ : Finset (Finset (Fin n))}
    (hanti : IsAntichain (· ⊆ ·) (ℱ : Set (Finset (Fin n))))
    (hprof : ∀ k ≤ n, f k ≤ (ℱ.filter (fun A => A.card = k)).card) :
    ∀ k ≤ n, shadowRec n f k ≤ n.choose k := by
  classical
  -- Induct downward via d = n - k: maintain a family 𝒰_d of (n - d)-sets such that
  -- every set in 𝒰_d is a subset of some set in ℱ of size ≥ n - d, and #𝒰_d ≥ shadowRecAux n f d.
  suffices h : ∀ d ≤ n, ∃ 𝒰 : Finset (Finset (Fin n)),
      (𝒰 : Set (Finset (Fin n))).Sized (n - d) ∧
      (∀ U ∈ 𝒰, ∃ A ∈ ℱ, U ⊆ A) ∧
      shadowRecAux n f d ≤ 𝒰.card by
    intro k hk
    obtain ⟨𝒰, hsz, _, hcard⟩ := h (n - k) (Nat.sub_le n k)
    have hsub : 𝒰 ⊆ (univ : Finset (Fin n)).powersetCard (n - (n - k)) := fun U hU =>
      mem_powersetCard.mpr ⟨subset_univ U, hsz hU⟩
    have hle := card_le_card hsub
    rw [card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.sub_sub_self hk] at hle
    exact le_trans hcard hle
  intro d
  induction d with
  | zero =>
    intro _
    refine ⟨ℱ.filter (fun A => A.card = n), ?_, ?_, ?_⟩
    · intro U hU; exact (mem_filter.mp hU).2
    · intro U hU; exact ⟨U, (mem_filter.mp hU).1, Subset.rfl⟩
    · simpa [shadowRecAux] using hprof n le_rfl
  | succ d ih =>
    intro hd
    obtain ⟨𝒰, h𝒰sz, h𝒰sub, h𝒰card⟩ := ih (by omega)
    let ℱk := ℱ.filter (fun A => A.card = n - (d + 1))
    -- ∂ 𝒰 and ℱk are DISJOINT by the antichain property!
    have hdisj : Disjoint (∂ 𝒰) ℱk := by
      rw [disjoint_left]
      intro T hT hTk
      obtain ⟨U, hU, a, ha, rfl⟩ := mem_shadow_iff.mp hT
      obtain ⟨A, hA, hUA⟩ := h𝒰sub U hU
      have hTA : U.erase a ⊆ A := (erase_subset a U).trans hUA
      have hTℱ : U.erase a ∈ ℱ := (mem_filter.mp hTk).1
      have hTcard : (U.erase a).card = n - (d + 1) := (mem_filter.mp hTk).2
      have hUcard : U.card = n - d := h𝒰sz hU
      have hAcard : n - d ≤ A.card := hUcard ▸ card_le_card hUA
      have hne : U.erase a ≠ A := fun heq => by rw [heq] at hTcard; omega
      exact hanti hTℱ hA hne hTA
    -- Apply Kruskal-Katona to 𝒰: #(∂ 𝒰) ≥ lowerShadow (shadowRecAux n f d) (n - d)
    have hshadow_le : lowerShadow (shadowRecAux n f d) (n - d) ≤ (∂ 𝒰).card := by
      have hle_choose : shadowRecAux n f d ≤ n.choose (n - d) := by
        have hsub : 𝒰 ⊆ (univ : Finset (Fin n)).powersetCard (n - d) := fun U hU =>
          mem_powersetCard.mpr ⟨subset_univ U, h𝒰sz hU⟩
        have := card_le_card hsub
        rw [card_powersetCard, Finset.card_univ, Fintype.card_fin] at this
        exact le_trans h𝒰card this
      obtain ⟨𝒞, h𝒞seg, h𝒞card⟩ := exists_isInitSeg_card n (n - d) (shadowRecAux n f d) hle_choose
      have hkk := Finset.kruskal_katona h𝒰sz (h𝒞card.symm ▸ h𝒰card) h𝒞seg
      rw [card_shadow_isInitSeg h𝒞seg, h𝒞card] at hkk
      exact hkk
    refine ⟨∂ 𝒰 ∪ ℱk, ?_, ?_, ?_⟩
    · intro T hT
      rcases mem_union.mp hT with h1 | h2
      · obtain ⟨U, hU, a, ha, rfl⟩ := mem_shadow_iff.mp h1
        rw [card_erase_of_mem ha, h𝒰sz hU]; omega
      · exact (mem_filter.mp h2).2
    · intro T hT
      rcases mem_union.mp hT with h1 | h2
      · obtain ⟨U, hU, a, ha, rfl⟩ := mem_shadow_iff.mp h1
        obtain ⟨A, hA, hUA⟩ := h𝒰sub U hU
        exact ⟨A, hA, (erase_subset a U).trans hUA⟩
      · exact ⟨T, (mem_filter.mp h2).1, Subset.rfl⟩
    · rw [card_union_of_disjoint hdisj, shadowRecAux]
      exact Nat.add_le_add hshadow_le (hprof (n - (d + 1)) (by omega))

/-- **Daykin–Godfrey–Hilton (Sufficiency):**
If `shadowRec n f k ≤ n.choose k` for every `k ≤ n`, then there exists an antichain
`ℱ ⊆ 2^[Fin n]` with exact profile `f` on `{0, ..., n}`. -/
theorem dgh_sufficient {n : ℕ} {f : ℕ → ℕ}
    (hbound : ∀ k ≤ n, shadowRec n f k ≤ n.choose k) :
    ∃ ℱ : Finset (Finset (Fin n)),
      IsAntichain (· ⊆ ·) (ℱ : Set (Finset (Fin n))) ∧
      ∀ k ≤ n, (ℱ.filter (fun A => A.card = k)).card = f k := by
  classical
  -- For each k ≤ n, pick the colex initial segment 𝒮 k of size shadowRec n f k.
  have hex : ∀ k, k ≤ n → ∃ 𝒞 : Finset (Finset (Fin n)),
      Colex.IsInitSeg 𝒞 k ∧ 𝒞.card = shadowRec n f k :=
    fun k hk => exists_isInitSeg_card n k (shadowRec n f k) (hbound k hk)
  choose 𝒮 h𝒮seg h𝒮card using hex
  -- Define level k of ℱ as 𝒮 k \ ∂ (𝒮 (k + 1)) (or 𝒮 n for k = n)
  let level (k : ℕ) : Finset (Finset (Fin n)) :=
    if hk : k < n then 𝒮 k (by omega) \ ∂ (𝒮 (k + 1) (by omega))
    else if hk2 : k = n then 𝒮 n le_rfl
    else ∅
  -- Key: for k < n, ∂ (𝒮 (k + 1)) ⊆ 𝒮 k because both are colex initial segments of k-sets
  -- and #(∂ (𝒮 (k + 1))) = lowerShadow (shadowRec n f (k + 1)) (k + 1) ≤ shadowRec n f k = #(𝒮 k)!
  have hshad_sub : ∀ k (hk : k < n), ∂ (𝒮 (k + 1) (by omega)) ⊆ 𝒮 k (by omega) := by
    intro k hk
    have hseg1 : Colex.IsInitSeg (∂ (𝒮 (k + 1) (by omega))) k := by
      have := (h𝒮seg (k + 1) (by omega)).shadow
      simpa using this
    have hseg2 : Colex.IsInitSeg (𝒮 k (by omega)) k := h𝒮seg k (by omega)
    have hcard_le : (∂ (𝒮 (k + 1) (by omega))).card ≤ (𝒮 k (by omega)).card := by
      rw [card_shadow_isInitSeg (h𝒮seg (k + 1) (by omega)), h𝒮card (k + 1) (by omega),
          h𝒮card k (by omega), shadowRec_step n f hk]
      exact Nat.le_add_right _ _
    rcases hseg1.total hseg2 with hsub | hsup
    · exact hsub
    · exact (eq_of_subset_of_card_le hsup hcard_le).symm ▸ Subset.rfl
  -- Iterated inclusion: if A ∈ 𝒮 k₁, B ∈ 𝒮 k₂? Better: if A ∈ 𝒮 k₁ and A ⊆ B with B ∈ 𝒮 k₂ and k₁ < k₂,
  -- then A ∈ ∂ (𝒮 (k₁ + 1))!
  have hiter_sub : ∀ k₁ k₂ (hk₂ : k₂ ≤ n) (hlt : k₁ < k₂) (A B : Finset (Fin n)),
      A.card = k₁ → B ∈ 𝒮 k₂ hk₂ → A ⊆ B → A ∈ ∂ (𝒮 (k₁ + 1) (by omega)) := by
    intro k₁ k₂ hk₂ hlt A B hAc hB hAB
    -- Induct on d = k₂ - (k₁ + 1)
    obtain ⟨d, hd⟩ : ∃ d, k₂ = k₁ + 1 + d := ⟨k₂ - (k₁ + 1), by omega⟩
    subst hd
    induction d generalizing B with
    | zero =>
      -- B ∈ 𝒮 (k₁ + 1), A ⊆ B, A.card = k₁, B.card = k₁ + 1 => A = B.erase a ∈ ∂ (𝒮 (k₁ + 1))!
      have hBc : B.card = k₁ + 1 := (h𝒮seg (k₁ + 1) hk₂).1 hB
      have hdiff_card : (B \ A).card = 1 := by rw [card_sdiff hAB, hBc, hAc]; omega
      obtain ⟨a, ha⟩ := card_eq_one.mp hdiff_card
      have haB : a ∈ B := (mem_sdiff.mp (ha ▸ mem_singleton_self a)).1
      have haA : a ∉ A := (mem_sdiff.mp (ha ▸ mem_singleton_self a)).2
      have hAeq : B.erase a = A := by
        ext x
        simp only [mem_erase]
        constructor
        · rintro ⟨hne, hxB⟩
          exact Classical.byContradiction fun hxA => by
            have : x ∈ B \ A := mem_sdiff.mpr ⟨hxB, hxA⟩
            rw [ha, mem_singleton] at this
            exact hne this
        · intro hxA
          exact ⟨fun heq => haA (heq ▸ hxA), hAB hxA⟩
      exact mem_shadow_iff.mpr ⟨B, hB, a, haB, hAeq⟩
    | succ d ih =>
      -- Pick any a ∈ B \ A; then B.erase a ∈ ∂ (𝒮 (k₁ + 1 + d + 1)) ⊆ 𝒮 (k₁ + 1 + d), and A ⊆ B.erase a!
      have hBc : B.card = k₁ + 1 + (d + 1) := (h𝒮seg (k₁ + 1 + (d + 1)) hk₂).1 hB
      have hne : (B \ A).Nonempty := by
        rw [← Finset.card_pos, card_sdiff hAB, hBc, hAc]; omega
      obtain ⟨a, ha⟩ := hne
      have haB : a ∈ B := (mem_sdiff.mp ha).1
      have haA : a ∉ A := (mem_sdiff.mp ha).2
      have hBer_mem : B.erase a ∈ 𝒮 (k₁ + 1 + d) (by omega) :=
        hshad_sub (k₁ + 1 + d) (by omega) (mem_shadow_iff.mpr ⟨B, hB, a, haB, rfl⟩)
      have hABer : A ⊆ B.erase a := fun x hx =>
        mem_erase.mpr ⟨fun heq => haA (heq ▸ hx), hAB hx⟩
      exact ih (B := B.erase a) (hk₂ := by omega) (hlt := by omega) (hB := hBer_mem) (hAB := hABer)
  let ℱ : Finset (Finset (Fin n)) := (range (n + 1)).biUnion level
  have hlevel_card : ∀ k (hk : k ≤ n), (level k).card = f k := by
    intro k hk
    unfold level
    split_ifs with hlt heq
    · rw [card_sdiff (hshad_sub k hlt), h𝒮card k hk,
          card_shadow_isInitSeg (h𝒮seg (k + 1) (by omega)), h𝒮card (k + 1) (by omega),
          shadowRec_step n f hlt]
      omega
    · subst heq
      rw [h𝒮card k le_rfl, shadowRec_top]
    · omega
  have hlevel_sized : ∀ k (hk : k ≤ n), ∀ A ∈ level k, A.card = k := by
    intro k hk A hA
    unfold level at hA
    split_ifs at hA with hlt heq
    · exact (h𝒮seg k hk).1 (mem_sdiff.mp hA).1
    · subst heq; exact (h𝒮seg k le_rfl).1 hA
    · omega
  refine ⟨ℱ, ?_, ?_⟩
  · -- Antichain proof
    intro A hA B hB hne hAB
    simp only [mem_coe, ℱ, mem_biUnion, mem_range] at hA hB
    obtain ⟨k₁, hk₁, hA₁⟩ := hA
    obtain ⟨k₂, hk₂, hB₂⟩ := hB
    have hAc : A.card = k₁ := hlevel_sized k₁ (by omega) A hA₁
    have hBc : B.card = k₂ := hlevel_sized k₂ (by omega) B hB₂
    have hlt : k₁ < k₂ := by
      have hle : k₁ ≤ k₂ := hAc ▸ hBc ▸ card_le_card hAB
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact absurd (eq_of_subset_of_card_le hAB (by omega)) hne
      · exact hlt
    have hB𝒮 : B ∈ 𝒮 k₂ (by omega) := by
      unfold level at hB₂
      split_ifs at hB₂ with h1 h2
      · exact (mem_sdiff.mp hB₂).1
      · subst h2; exact hB₂
      · omega
    have hA_in_shad : A ∈ ∂ (𝒮 (k₁ + 1) (by omega)) :=
      hiter_sub k₁ k₂ (by omega) hlt A B hAc hB𝒮 hAB
    unfold level at hA₁
    rw [dif_pos (by omega : k₁ < n)] at hA₁
    exact (mem_sdiff.mp hA₁).2 hA_in_shad
  · -- Profile cardinality proof
    intro k hk
    have hfilt : ℱ.filter (fun A => A.card = k) = level k := by
      ext A
      simp only [mem_filter, ℱ, mem_biUnion, mem_range]
      constructor
      · rintro ⟨⟨k', hk', hAk'⟩, hAc⟩
        have : k' = k := (hlevel_sized k' (by omega) A hAk').symm.trans hAc
        subst this; exact hAk'
      · intro hAk
        exact ⟨⟨k, by omega, hAk⟩, hlevel_sized k hk A hAk⟩
    rw [hfilt, hlevel_card k hk]

end Erdos776
