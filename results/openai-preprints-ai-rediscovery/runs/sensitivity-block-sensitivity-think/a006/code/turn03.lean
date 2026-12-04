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

namespace CoalitionExchange

open scoped Classical BigOperators

private theorem donor_flip {I : Type} (y : I → Bool) (T D : Finset I)
    (h : T ⊆ D) : flip (flip y T) (D \ T) = flip y D := by
  classical
  funext i
  by_cases ht : i ∈ T
  · simp [flip, ht, h ht]
  · by_cases hd : i ∈ D <;> simp [flip, ht, hd]

private theorem receiver_flip {I : Type} (y : I → Bool) (T A U : Finset I)
    (ha : Disjoint T A) (hu : U ⊆ T) :
    flip (flip y T) (A ∪ (T \ U)) = flip (flip y A) U := by
  classical
  funext i
  by_cases ht : i ∈ T
  · have hn : i ∉ A := fun h => Finset.disjoint_left.mp ha ht h
    by_cases hi : i ∈ U <;> simp [flip, ht, hn, hi]
  · have hn : i ∉ U := fun h => ht (hu h)
    by_cases hi : i ∈ A <;> simp [flip, ht, hn, hi]

private theorem square_transfer {m n t : ℕ} (ht : 0 < t)
    (h : (m + t)^2 + n^2 ≤ m^2 + (n + t)^2) : m ≤ n := by
  by_contra! hlt
  nlinarith only [Nat.mul_lt_mul_of_pos_right hlt ht, h]

/-- Move a nonempty coalition `T` out of a donor block `d`. If the new
base has the old color and all blocks except `d,l` survive unchanged,
then the endpoint of `l` loses its color under *every* nonempty subflip
of `T`, not just the full flip. Moreover `l` is smaller than `d` by at
least `|T|`. In particular a coalition of size `|B d| - 1` can have a
unique loss only at a singleton block. -/
theorem stable_coalition_loss {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (x : I → Bool) (initial : J → Finset I)
    (hs : ∀ j, f (flip x (initial j)) ≠ f x)
    (hd : ∀ i j, i ≠ j → Disjoint (initial i) (initial j)) :
    ∃ (y : I → Bool) (B : J → Finset I),
      f y = f x ∧ (∀ j, f (flip y (B j)) ≠ f y) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      ∀ d l : J, d ≠ l → ∀ T : Finset I, T.Nonempty → T ⊆ B d →
        f (flip y T) = f y →
        (∀ j, j ≠ d → j ≠ l → f (flip (flip y T) (B j)) ≠ f y) →
        (B l).card + T.card ≤ (B d).card ∧
          ∀ U : Finset I, U.Nonempty → U ⊆ T →
            f (flip (flip y (B l)) U) = f y := by
  classical
  let states := Finset.univ.filter fun p : (I → Bool) × (J → Finset I) =>
    f p.1 = f x ∧ (∀ j, f (flip p.1 (p.2 j)) ≠ f p.1) ∧
      ∀ i j, i ≠ j → Disjoint (p.2 i) (p.2 j)
  have memSt (p : (I → Bool) × (J → Finset I)) :
      p ∈ states ↔ f p.1 = f x ∧ (∀ j, f (flip p.1 (p.2 j)) ≠ f p.1) ∧
        ∀ i j, i ≠ j → Disjoint (p.2 i) (p.2 j) := by simp [states]
  let vol (B : J → Finset I) := ∑ j, (B j).card
  let sq (B : J → Finset I) := ∑ j, (B j).card ^ 2
  obtain ⟨p, hp, hmin⟩ := states.exists_min_image (fun p => vol p.2)
    ⟨(x, initial), (memSt _).mpr ⟨rfl, hs, hd⟩⟩
  let low := states.filter fun q => vol q.2 = vol p.2
  obtain ⟨⟨y, B⟩, hlow, hmax⟩ := low.exists_max_image (fun q => sq q.2)
    ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  have hst := (Finset.mem_filter.mp hlow).1
  have hvB : vol B = vol p.2 := (Finset.mem_filter.mp hlow).2
  obtain ⟨hy, hB, hdis⟩ := (memSt _).mp hst
  refine ⟨y, B, hy, hB, hdis, ?_⟩
  intro d l hdl T hne hT hz hsurvive
  have hTl : Disjoint T (B l) := Finset.disjoint_left.mpr fun ht hl =>
    Finset.disjoint_left.mp (hdis d l hdl) (hT ht) hl
  have rem_other (j : J) (hj : j ≠ d) : B j \ T = B j := by
    ext i
    simp only [Finset.mem_sdiff]
    exact ⟨And.left, fun hi => ⟨hi, fun ht =>
      Finset.disjoint_left.mp (hdis j d hj) hi (hT ht)⟩⟩
  let M (R : Finset I) (j : J) := (B j \ T) ∪ (if j = l then R else ∅)
  have md (R : Finset I) : M R d = B d \ T := by simp [M, hdl]
  have ml (R : Finset I) : M R l = B l ∪ R := by simp [M, rem_other l hdl.symm]
  have mo (R : Finset I) (j : J) (hjd : j ≠ d) (hjl : j ≠ l) :
      M R j = B j := by simp [M, rem_other j hjd, hjl]
  have mdis (R : Finset I) (hR : R ⊆ T) (i j : J) (hij : i ≠ j) :
      Disjoint (M R i) (M R j) := by
    apply Finset.disjoint_left.mpr
    intro t hti htj
    by_cases ht : t ∈ T
    · have eq_l (k : J) (hk : t ∈ M R k) : k = l := by
        by_contra hn
        simpa [M, hn, ht] using hk
      exact hij ((eq_l i hti).trans (eq_l j htj).symm)
    · have hr : t ∉ R := fun h => ht (hR h)
      have old (k : J) (hk : t ∈ M R k) : t ∈ B k := by
        by_cases hl : k = l <;> simpa [M, hl, ht, hr] using hk
      exact Finset.disjoint_left.mp (hdis i j hij) (old i hti) (old j htj)
  let K := ((Finset.univ : Finset J).erase d).erase l
  have hld : l ∈ (Finset.univ : Finset J).erase d :=
    Finset.mem_erase.mpr ⟨hdl.symm, Finset.mem_univ _⟩
  have two (g : J → ℕ) : (∑ j, g j) = (∑ j ∈ K, g j) + g l + g d := by
    dsimp only [K]
    rw [Finset.sum_erase_add _ _ hld, Finset.sum_erase_add _ _ (Finset.mem_univ d)]
  have trade (g : Finset I → ℕ) (R : Finset I) :
      (∑ j, g (M R j)) + g (B l) + g (B d) =
        (∑ j, g (B j)) + g (B l ∪ R) + g (B d \ T) := by
    have hr : (∑ j ∈ K, g (M R j)) = ∑ j ∈ K, g (B j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hh := Finset.mem_erase.mp hj
      rw [mo R j (Finset.mem_erase.mp hh.2).1 hh.1]
    rw [two (fun j => g (M R j)), two (fun j => g (B j)), hr, md, ml]
    omega
  have test (U : Finset I) (hu : U ⊆ T)
      (hok : f (flip (flip y (B l)) U) ≠ f y) :
      U.card = 0 ∧ (B l).card + T.card ≤ (B d).card := by
    let R := T \ U
    have hR : R ⊆ T := Finset.sdiff_subset
    have hrdis : Disjoint (B l) R := Finset.disjoint_left.mpr fun hl hr =>
      Finset.disjoint_left.mp hTl (hR hr) hl
    have hM : (flip y T, M R) ∈ states := by
      apply (memSt _).mpr
      refine ⟨hz.trans hy, ?_, mdis R hR⟩
      intro j
      change f (flip (flip y T) (M R j)) ≠ f (flip y T)
      rw [hz]
      by_cases hj : j = d
      · subst j
        rw [md, donor_flip y T (B d) hT]
        exact hB d
      by_cases hl : j = l
      · subst j
        rw [ml]
        exact (receiver_flip y T (B l) U hTl hu) ▸ hok
      rw [mo R j hj hl]
      exact hsurvive j hj hl
    have hvol : vol B ≤ vol (M R) := hvB.trans_le (hmin _ hM)
    have hv := trade Finset.card R
    change vol (M R) + (B l).card + (B d).card =
      vol B + (B l ∪ R).card + (B d \ T).card at hv
    have hadd := Finset.card_union_of_disjoint hrdis
    have hsub := Finset.card_sdiff_of_subset hT
    have hrsize : R.card = T.card - U.card := Finset.card_sdiff_of_subset hu
    have htd := Finset.card_le_card hT
    have hut := Finset.card_le_card hu
    rw [hadd, hsub] at hv
    have huz : U.card = 0 := by omega
    have heq : vol (M R) = vol B := by omega
    have heqR : R.card = T.card := by omega
    have hMlow : (flip y T, M R) ∈ low := Finset.mem_filter.mpr ⟨hM, heq.trans hvB⟩
    have hsq : sq (M R) ≤ sq B := hmax _ hMlow
    have hq := trade (fun A => A.card ^ 2) R
    change sq (M R) + (B l).card ^ 2 + (B d).card ^ 2 =
      sq B + (B l ∪ R).card ^ 2 + (B d \ T).card ^ 2 at hq
    rw [hadd, hsub, heqR] at hq
    have hquad : ((B l).card + T.card)^2 + ((B d).card - T.card)^2 ≤
        (B l).card^2 + (((B d).card - T.card) + T.card)^2 := by
      rw [Nat.sub_add_cancel htd]
      omega
    have hh := square_transfer (Finset.card_pos.mpr hne) hquad
    exact ⟨huz, by omega⟩
  have empty_ok : f (flip (flip y (B l)) ∅) ≠ f y := by
    have h : flip (flip y (B l)) ∅ = flip y (B l) := by
      funext i
      simp [flip]
    rw [h]
    exact hB l
  refine ⟨(test ∅ (Finset.empty_subset _) empty_ok).2, ?_⟩
  intro U hU hut
  by_contra hn
  have hzero := (test U hut hn).1
  have hpos := Finset.card_pos.mpr hU
  omega

end CoalitionExchange



end Problem
