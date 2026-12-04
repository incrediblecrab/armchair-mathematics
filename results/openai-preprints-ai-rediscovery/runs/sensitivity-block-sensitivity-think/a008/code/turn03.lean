import Mathlib

open scoped Classical

namespace Problem

noncomputable def flip {I : Type} (x : I → Bool) (B : Finset I) : I → Bool :=
  fun i => if i ∈ B then !(x i) else x i

noncomputable def sensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  (Finset.univ.filter fun i => f (flip x {i}) ≠ f x).card

noncomputable def sensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (sensitivityAt f)

noncomputable def blockSensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  Finset.univ.sup fun blocks : Finset (Finset I) =>
    if (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B.Nonempty ∧ f (flip x B) ≠ f x)
    then blocks.card else 0

noncomputable def blockSensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (blockSensitivityAt f)

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
    (blockSensitivity f : ℝ) ≤ C * (sensitivity f : ℝ) ^ 2

-- library carried over from sensitivity-block-sensitivity-v3-r1

-- from e01/library/l00
abbrev S2Star := ℕ × ℕ × ℕ × ℕ

def s2Edge (v w : ℕ) : Bool :=
  [1, 2, 4, 8, 16, 32].contains (v ^^^ w)

def s2Star (p : S2Star) : Bool :=
  let (v,a,b,c) := p
  decide (v < 64) && s2Edge v a && s2Edge v b && s2Edge v c &&
    (a != b) && (a != c) && (b != c)

def s2Agree (f : ℕ → Bool) (p : S2Star) : Bool :=
  let (v,a,b,c) := p
  (f v == f a) || (f v == f b) || (f v == f c)

private def s2Core : List S2Star := [
  (3,2,1,7), (3,2,1,11), (3,2,1,19), (3,2,1,35),
  (6,7,14,38), (6,4,2,22), (10,11,14,42), (10,8,2,26),
  (12,13,8,4), (12,14,8,4), (12,8,4,28), (12,8,4,44),
  (14,10,6,30), (14,10,6,46), (16,18,20,48), (17,16,21,1),
  (17,19,25,49), (18,19,22,50), (18,19,26,50), (18,16,22,2),
  (20,21,28,52), (20,22,16,4), (20,22,28,52), (21,23,29,53),
  (23,19,31,7), (24,26,16,8), (25,27,29,57), (27,31,19,11),
  (28,29,24,20), (30,31,26,22), (36,37,44,52), (36,38,32,4),
  (37,39,33,45), (39,35,47,7), (45,44,47,13), (46,47,42,38),
  (48,49,32,16), (48,50,32,16), (48,52,32,16), (49,53,57,33)
]

theorem s2_noThreePairs (f : ℕ → Bool)
    (hs : ∀ p : S2Star, s2Star p = true → s2Agree f p = true)
    (hp : f 3 = true ∧ f 12 = true ∧ f 48 = true ∧
          f 1 = false ∧ f 2 = false ∧ f 4 = false ∧
          f 8 = false ∧ f 16 = false ∧ f 32 = false) : False := by
  have valid : s2Core.all s2Star = true := by decide
  have cover : s2Core.all (s2Agree f) = true := by
    exact List.all_eq_true.mpr fun p hp' => hs p (List.all_eq_true.mp valid p hp')
  clear hs valid
  simp only [s2Core, List.all_cons, List.all_nil, s2Agree] at cover
  bv_decide

-- from e02/library/l00
namespace Problem

noncomputable def orbitQueryCell {I : Type} [Fintype I]
    (x : I → Bool) (T : Finset I) (c : Bool) :
    Finset ((I → Bool) → Bool) := by
  classical
  exact Finset.univ.filter fun g =>
    g x = c ∧ ∀ i ∈ T, g (flip x {i}) ≠ g x

theorem orbitQuery_cutoff {I : Type} [Fintype I]
    (s : ℕ) (w : ((I → Bool) → Bool) → ℝ)
    (hw : ∀ g, 0 ≤ w g)
    (budget : ∀ (x : I → Bool) (T : Finset I), T.card = s → ∀ c : Bool,
      (∑ g ∈ orbitQueryCell x T c,
        w g * ((sensitivityAt g x : ℝ) - (s : ℝ))) ≤ 0) :
    ∀ f, 0 < w f → sensitivity f ≤ s := by
  classical
  intro f hf
  unfold sensitivity
  apply Finset.sup_le
  intro x _
  by_contra! hbad
  let U : Finset I := Finset.univ.filter fun i => f (flip x {i}) ≠ f x
  have hsize : s ≤ U.card := by
    change s ≤ sensitivityAt f x
    exact hbad.le
  obtain ⟨T, hTU, hcard⟩ := Finset.exists_subset_card_eq hsize
  have mem_cell (g : (I → Bool) → Bool) :
      g ∈ orbitQueryCell x T (f x) ↔
        g x = f x ∧ ∀ i ∈ T, g (flip x {i}) ≠ g x := by
    simp only [orbitQueryCell, Finset.mem_filter, Finset.mem_univ, true_and]
  have hfc : f ∈ orbitQueryCell x T (f x) := by
    refine (mem_cell f).mpr ⟨rfl, ?_⟩
    intro i hi
    have hu : i ∈ U := hTU hi
    exact (Finset.mem_filter.mp hu).2
  have hmin (g : (I → Bool) → Bool) (hg : g ∈ orbitQueryCell x T (f x)) :
      s ≤ sensitivityAt g x := by
    rw [← hcard]
    unfold sensitivityAt
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((mem_cell g).mp hg).2 i hi⟩
  have hnon (g : (I → Bool) → Bool) (hg : g ∈ orbitQueryCell x T (f x)) :
      0 ≤ w g * ((sensitivityAt g x : ℝ) - (s : ℝ)) := by
    apply mul_nonneg (hw g) (sub_nonneg.mpr ?_)
    exact_mod_cast hmin g hg
  have hpos : 0 < w f * ((sensitivityAt f x : ℝ) - (s : ℝ)) := by
    apply mul_pos hf (sub_pos.mpr ?_)
    exact_mod_cast hbad
  exact (not_lt_of_ge (budget x T hcard (f x)))
    (lt_of_lt_of_le hpos (Finset.single_le_sum hnon hfc))

end Problem

-- from e04/library/l00
namespace Problem

theorem seven_cycle_budget_contra (p q u v : ℝ)
    (hs : 18 * p ≤ 2) (hp : 18 * (1 - q) ≤ 2)
    (hss : 4 * (q - p) + 15 * (u - p) ≤ 4 * (1 - p))
    (hps : 2 * (q - p) + 15 * (q - v) ≤ 4 * q)
    (hsss : 6 * (v - u) ≤ 4 * (1 - u)) : False := by
  linarith only [hs, hp, hss, hps, hsss]

end Problem

/-- At the weighted budget `(3,3/2)`, a zero-certificate larger than nine
forces a restriction on seven or eight coordinates tiled by disjoint
accepting singletons and pairs (take `k = 6`). -/
theorem short_packing_or_zero_certificate {I : Type} [DecidableEq I]
    (g : Finset I → Bool) (U : Finset I) (k : ℕ) (hzero : g ∅ = false)
    (h₀ : ∀ A ⊆ U, g A = false →
      3 * (A.filter fun i => g (A.erase i) = true).card +
      2 * ((U \ A).filter fun i => g (insert i A) = true).card ≤ 6)
    (h₁ : ∀ A ⊆ U, g A = true →
      3 * (A.filter fun i => g (A.erase i) = false).card +
      2 * ((U \ A).filter fun i => g (insert i A) = false).card ≤ 9) :
    (∃ C ⊆ U, C.card ≤ k + 3 ∧ ∀ A ⊆ U \ C, g A = false) ∨
    ∃ T ⊆ U, k < T.card ∧ T.card ≤ k + 2 ∧
      ∃ F : Finset (Finset I), T = F.biUnion id ∧
        (∀ A ∈ F, g A = true ∧ A.card ≤ 2) ∧
        (∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B) := by
  classical
  let Pack (T : Finset I) : Prop :=
    ∃ F : Finset (Finset I), T = F.biUnion id ∧
      (∀ A ∈ F, g A = true ∧ A.card ≤ 2) ∧
      (∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B)
  let cand := U.powerset.filter fun T => T.card ≤ k + 2 ∧ Pack T
  have memCand (T : Finset I) :
      T ∈ cand ↔ T ⊆ U ∧ T.card ≤ k + 2 ∧ Pack T := by simp [cand]
  have emptyPack : Pack ∅ := ⟨∅, by simp, by simp, by simp⟩
  have hne : cand.Nonempty :=
    ⟨∅, (memCand _).mpr ⟨Finset.empty_subset _, by simp, emptyPack⟩⟩
  obtain ⟨T, hmT, hmax⟩ := Finset.exists_max_image cand (fun T => T.card) hne
  obtain ⟨hTU, hcap, hp⟩ := (memCand T).mp hmT
  by_cases hk : k < T.card
  · exact Or.inr ⟨T, hTU, hk, hcap, hp⟩
  let R := U \ T
  have hRU : R ⊆ U := fun _ hi => (Finset.mem_sdiff.mp hi).1
  have short (A : Finset I) (hAR : A ⊆ R) (ha2 : A.card ≤ 2) : g A = false := by
    cases ha : g A with
    | false => rfl
    | true =>
      exfalso
      have ha0 : 0 < A.card := by
        by_contra! hz
        have he : A = ∅ := Finset.card_eq_zero.mp (by omega)
        simp [he, hzero] at ha
      have hd : Disjoint A T :=
        Finset.disjoint_left.mpr fun i hi => (Finset.mem_sdiff.mp (hAR hi)).2
      have hcard := Finset.card_union_of_disjoint hd
      obtain ⟨F, heq, hF, hdis⟩ := hp
      have hFT {B : Finset I} (hb : B ∈ F) : B ⊆ T := by
        intro j hj
        rw [heq]
        exact Finset.mem_biUnion.mpr ⟨B, hb, hj⟩
      have hdF {B : Finset I} (hb : B ∈ F) : Disjoint A B :=
        Finset.disjoint_left.mpr fun _ hi hj => Finset.disjoint_left.mp hd hi (hFT hb hj)
      have hnew : Pack (A ∪ T) := by
        refine ⟨insert A F, ?_, ?_, ?_⟩
        · rw [heq]
          simp
        · intro B hb
          rcases Finset.mem_insert.mp hb with e | e
          · subst B
            exact ⟨ha, ha2⟩
          · exact hF B e
        · intro B hb C hc hbc
          rcases Finset.mem_insert.mp hb with eb | eb
          · subst B
            rcases Finset.mem_insert.mp hc with ec | ec
            · exact (hbc ec.symm).elim
            · exact hdF ec
          · rcases Finset.mem_insert.mp hc with ec | ec
            · subst C
              exact (hdF eb).symm
            · exact hdis B eb C ec hbc
      have hh := hmax (A ∪ T) ((memCand _).mpr
        ⟨Finset.union_subset (hAR.trans hRU) hTU, by omega, hnew⟩)
      change (A ∪ T).card ≤ T.card at hh
      omega

  let Z := R.powerset.filter fun A => g A = false
  have memZ (A : Finset I) : A ∈ Z ↔ A ⊆ R ∧ g A = false := by simp [Z]
  obtain ⟨H, hmH, hmaxH⟩ := Finset.exists_max_image Z (fun A => A.card)
    (show Z.Nonempty from ⟨∅, (memZ _).mpr ⟨Finset.empty_subset _, hzero⟩⟩)
  obtain ⟨hHR, hH⟩ := (memZ H).mp hmH
  have tail : R \ H ⊆ ((U \ H).filter fun i => g (insert i H) = true) := by
    intro i hi
    obtain ⟨hiR, hiH⟩ := Finset.mem_sdiff.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hRU hiR, hiH⟩, ?_⟩
    cases hv : g (insert i H) with
    | true => rfl
    | false =>
      have hh := hmaxH (insert i H) ((memZ _).mpr
        ⟨Finset.insert_subset_iff.mpr ⟨hiR, hHR⟩, hv⟩)
      change (insert i H).card ≤ H.card at hh
      simp [hiH] at hh
  have htail : (R \ H).card ≤ 3 := by
    have := Finset.card_le_card tail
    have := h₀ H (hHR.trans hRU) hH
    omega

  -- A smallest rejecting set above an accepting set cannot occur in H.
  have neutral (A : Finset I) (hAH : A ⊆ H) : g A = false := by
    cases ha : g A with
    | false => rfl
    | true =>
      exfalso
      let Bad (n : ℕ) := ∃ S : Finset I, S ⊆ H ∧ S.card = n ∧
        g S = false ∧ ∃ B ⊆ S, g B = true
      have hex : ∃ n, Bad n := ⟨H.card, H, Finset.Subset.rfl, rfl, hH, A, hAH, ha⟩
      obtain ⟨S, hSH, hsize, hf, B, hBS, hb⟩ := Nat.find_spec hex
      have hSU := (hSH.trans hHR).trans hRU
      have liftPred (j : I) (hj : j ∈ S) (E : Finset I)
          (hE : E ⊆ S.erase j) (ht : g E = true) : g (S.erase j) = true := by
        cases he : g (S.erase j) with
        | true => rfl
        | false =>
          have hw : Bad (S.erase j).card :=
            ⟨_, (Finset.erase_subset _ _).trans hSH, rfl, he, E, hE, ht⟩
          have hm := Nat.find_min' hex hw
          rw [Finset.card_erase_of_mem hj] at hm
          have hs := Finset.card_pos.mpr (show S.Nonempty from ⟨j, hj⟩)
          omega
      obtain ⟨i, hiS, hiB⟩ : ∃ i ∈ S, i ∉ B := by
        by_contra! hall
        have he : B = S := Finset.ext fun j => ⟨fun hj => hBS hj, fun hj => hall j hj⟩
        simp [he, hf] at hb
      let V := S.erase i
      have hVS : V ⊆ S := Finset.erase_subset _ _
      have hVR := (hVS.trans hSH).trans hHR
      have ht : g V = true := liftPred i hiS B
        (fun j hj => Finset.mem_erase.mpr ⟨fun e => hiB (e ▸ hj), hBS hj⟩) hb
      let D := S.filter fun j => g (S.erase j) = true
      have hd : D.card ≤ 2 := by
        have := h₀ S hSU hf
        dsimp only [D]
        omega
      have hiD : i ∈ D := Finset.mem_filter.mpr ⟨hiS, ht⟩
      let yes := V.filter fun j => g (V.erase j) = true
      let no := V.filter fun j => g (V.erase j) = false
      have hyes : yes ⊆ D.erase i := by
        intro j hj
        obtain ⟨hjV, he⟩ := Finset.mem_filter.mp hj
        obtain ⟨hji, hjS⟩ := Finset.mem_erase.mp hjV
        refine Finset.mem_erase.mpr ⟨hji, Finset.mem_filter.mpr ⟨hjS, ?_⟩⟩
        apply liftPred j hjS (V.erase j) _ he
        intro v hv
        obtain ⟨hvj, hvV⟩ := Finset.mem_erase.mp hv
        exact Finset.mem_erase.mpr ⟨hvj, hVS hvV⟩
      have hy : yes.card ≤ 1 := by
        have hh := Finset.card_le_card hyes
        rw [Finset.card_erase_of_mem hiD] at hh
        omega
      have hn : no.card ≤ 2 := by
        have hh := h₁ V (hVR.trans hRU) ht
        have hm : i ∈ ((U \ V).filter fun j => g (insert j V) = false) :=
          Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hSU hiS, by simp [V]⟩,
            by simpa only [V, Finset.insert_erase hiS] using hf⟩
        have hh' := Finset.card_pos.mpr (Finset.nonempty_of_mem hm)
        dsimp only [no]
        omega
      have hcov : V ⊆ yes ∪ no := by
        intro j hj
        cases he : g (V.erase j) with
        | false => exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hj, he⟩))
        | true => exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hj, he⟩))
      have hthree : V.card ≤ 3 := by
        have hh := (Finset.card_le_card hcov).trans (Finset.card_union_le yes no)
        omega
      have hall : V ⊆ no := by
        intro j hj
        refine Finset.mem_filter.mpr ⟨hj, short _ ((Finset.erase_subset _ _).trans hVR) ?_⟩
        rw [Finset.card_erase_of_mem hj]
        omega
      have hh := short V hVR ((Finset.card_le_card hall).trans hn)
      simp [ht] at hh

  refine Or.inl ⟨T ∪ (R \ H), Finset.union_subset hTU
    (fun _ hi => hRU (Finset.mem_sdiff.mp hi).1), ?_, ?_⟩
  · have := Finset.card_union_le T (R \ H)
    omega
  · intro A hA
    apply neutral A
    intro i hi
    obtain ⟨hiU, hiC⟩ := Finset.mem_sdiff.mp (hA hi)
    have hiR : i ∈ R := Finset.mem_sdiff.mpr ⟨hiU, fun h => hiC (Finset.mem_union_left _ h)⟩
    by_contra hiH
    exact hiC (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hiR, hiH⟩))



end Problem
