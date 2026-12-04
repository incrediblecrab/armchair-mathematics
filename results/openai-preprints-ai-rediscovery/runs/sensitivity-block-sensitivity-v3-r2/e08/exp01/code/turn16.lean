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


-- from e01/library/l00
theorem independent_certificates_le_sensitivityAt
    {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool)
    (J : Finset (Finset I)) (cert : Finset I → Finset I)
    (hd : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint A B)
    (hc : ∀ B ∈ J, ∀ y : I → Bool,
      (∀ i ∈ cert B, y i = flip x B i) → f y ≠ f x)
    (hind : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint (cert A) B) :
    ∃ y : I → Bool, f y = f x ∧ J.card ≤ sensitivityAt f y := by
  classical
  let U := J.biUnion id
  let Z := U.powerset.filter fun S => f (flip x S) = f x
  have hflip0 : flip x ∅ = x := by
    funext i
    simp [flip]
  have hZ : (∅ : Finset I) ∈ Z :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by rw [hflip0]⟩
  obtain ⟨S, hSZ, hmax⟩ := Z.exists_max_image Finset.card ⟨∅, hZ⟩
  have hs : S ⊆ U ∧ f (flip x S) = f x := by simpa [Z] using hSZ
  have hmiss (B : {B // B ∈ J}) : ∃ i, i ∈ B.val ∧ i ∉ S := by
    by_contra! h
    apply hc B.val B.property (flip x S) ?_ hs.2
    intro i hi
    by_cases hib : i ∈ B.val
    · simp [flip, hib, h i hib]
    · have his : i ∉ S := by
        intro his
        have hiU : i ∈ J.biUnion id := hs.1 his
        obtain ⟨A, hA, hiA⟩ := Finset.mem_biUnion.mp hiU
        have hne : B.val ≠ A := by
          intro he
          exact hib (he.symm ▸ hiA)
        exact Finset.disjoint_left.mp (hind B.val B.property A hA hne) hi hiA
      simp [flip, hib, his]
  choose g hg hn using hmiss
  have hsing (i : I) (hiU : i ∈ U) (his : i ∉ S) :
      f (flip (flip x S) {i}) ≠ f (flip x S) := by
    have hiZ : insert i S ∉ Z := by
      intro hm
      have hle := hmax (insert i S) hm
      simp [his] at hle
    have hne : f (flip x (insert i S)) ≠ f x := by
      intro he
      exact hiZ (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hiU hs.1), he⟩)
    have hflip : flip (flip x S) {i} = flip x (insert i S) := by
      funext k
      by_cases hk : k = i
      · subst k
        simp [flip, his]
      · simp [flip, hk]
    rwa [hflip, hs.2]
  let D : Finset I :=
    Finset.univ.filter fun i => f (flip (flip x S) {i}) ≠ f (flip x S)
  let F : ↥J → ↥D :=
    fun B => ⟨g B, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hsing _ (Finset.mem_biUnion.mpr ⟨B.val, B.property, hg B⟩) (hn B)⟩⟩
  have hF : Function.Injective F := by
    intro A B hab
    have he : g A = g B := congrArg Subtype.val hab
    by_contra hAB
    have hne : A.val ≠ B.val := fun h => hAB (Subtype.ext h)
    exact Finset.disjoint_left.mp (hd A.val A.property B.val B.property hne)
      (hg A) (he.symm ▸ hg B)
  refine ⟨flip x S, hs.2, ?_⟩
  change J.card ≤ D.card
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F hF

namespace SmallRatio

variable {I K : Type} [DecidableEq I] [Fintype K]

def up (U : Finset I) (f : Finset I → Bool) (S : Finset I) :=
  U.filter fun j => j ∉ S ∧ f (insert j S) ≠ f S

def dn (U : Finset I) (f : Finset I → Bool) (S : Finset I) :=
  U.filter fun j => j ∈ S ∧ f (S.erase j) ≠ f S

def Cap (p q : ℕ) (U : Finset I) (f : Finset I → Bool) : Prop :=
  ∀ S ⊆ U, q * (up U f S).card + p * (dn U f S).card ≤
    if f S then 3*p else 3*q

theorem restrict_cap {p q : ℕ} {U : Finset I} {f : Finset I → Bool}
    (H : Cap p q U f) {i : I} (hi : i ∈ U) :
    Cap p q (U.erase i) (fun S => f (insert i S)) := by
  intro S hS
  have hu : up (U.erase i) (fun T => f (insert i T)) S ⊆ up U f (insert i S) := by
    intro j hj
    obtain ⟨hjU, hjS, hc⟩ := Finset.mem_filter.mp hj
    obtain ⟨hji, hj⟩ := Finset.mem_erase.mp hjU
    exact Finset.mem_filter.mpr ⟨hj, by simp [hji, hjS],
      by simpa only [Finset.insert_comm] using hc⟩
  have hd : dn (U.erase i) (fun T => f (insert i T)) S ⊆ dn U f (insert i S) := by
    intro j hj
    obtain ⟨hjU, hjS, hc⟩ := Finset.mem_filter.mp hj
    obtain ⟨hji, hj⟩ := Finset.mem_erase.mp hjU
    have he : (insert i S).erase j = insert i (S.erase j) := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_insert]
      grind
    exact Finset.mem_filter.mpr ⟨hj, Finset.mem_insert_of_mem hjS, by rwa [he]⟩
  exact (Nat.add_le_add (Nat.mul_le_mul_left q (Finset.card_le_card hu))
    (Nat.mul_le_mul_left p (Finset.card_le_card hd))).trans
    (H _ (Finset.insert_subset hi (hS.trans (Finset.erase_subset _ _))))

theorem min_row (f : Finset I → Bool) (B : Finset I) (hB : f B = true) :
    ∃ C ⊆ B, f C = true ∧ ∀ j ∈ C, f (C.erase j) = false := by
  let V := B.powerset.filter fun C => f C = true
  have hb : B ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hB⟩
  obtain ⟨C, hC, hmin⟩ := V.exists_min_image Finset.card ⟨_, hb⟩
  obtain ⟨hc, ha⟩ := Finset.mem_filter.mp hC
  have hsub := Finset.mem_powerset.mp hc
  refine ⟨C, hsub, ha, ?_⟩
  intro j hj
  cases hv : f (C.erase j) with
  | false => rfl
  | true =>
    have hh := hmin (C.erase j) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hsub), hv⟩)
    have he := Finset.card_erase_of_mem hj
    have hp := Finset.card_pos.mpr ⟨j, hj⟩
    omega

theorem local_budget {U C : Finset I} {f : Finset I → Bool} {p q : ℕ}
    (H : Cap p q U f) (hU : C ⊆ U) (ha : f C = true)
    (hd : ∀ i ∈ C, f (C.erase i) = false) :
    q * (up U f C).card + p * C.card ≤ 3*p := by
  have he : dn U f C = C := by
    ext i
    exact ⟨fun h => (Finset.mem_filter.mp h).2.1, fun hi =>
      Finset.mem_filter.mpr ⟨hU hi, hi, by simp [hd i hi, ha]⟩⟩
  simpa only [he, ha, Bool.true_eq, ↓reduceIte] using H C hU

-- A complete (non-minimum-witness) fractional packing bound for EVERY
-- p<q menu, including arbitrary accepted input rows, duplicates, zero
-- weights and unused coordinates. No prior finite obstruction is needed.
theorem fractional_bound {p q : ℕ} (hr : p < q) (w : K → ℝ)
    (hw : ∀ a, 0 ≤ w a) (U : Finset I) (f : Finset I → Bool)
    (B : K → Finset I) (H : Cap p q U f) (hz : f ∅ = false)
    (hB : ∀ a, B a ⊆ U ∧ f (B a) = true)
    (hl : ∀ j ∈ U, (∑ a : K, if j ∈ B a then w a else 0) ≤ 1) :
    2 * (∑ a : K, w a) ≤ 9 := by
  classical
  induction U using Finset.strongInductionOn generalizing f B with
  | H U ih =>
    let A := U.filter fun i => f {i} = true
    let V := A ∪ A.biUnion (fun j => up U f {j})
    have he : up U f ∅ = A := by
      ext i
      cases hv : f {i} <;> simp [up, A, hz, hv]
    have hcap := H ∅ (Finset.empty_subset _)
    rw [he, hz] at hcap
    have hA : A.card ≤ 3 := by
      by_contra! h
      have hh := Nat.mul_le_mul_left q (show 4 ≤ A.card by omega)
      simp at hcap
      omega
    have hsingle (j : I) (hj : j ∈ A) : (up U f {j}).card ≤ 1 := by
      obtain ⟨hjU, ha⟩ := Finset.mem_filter.mp hj
      have hc := local_budget H (Finset.singleton_subset_iff.mpr hjU) ha
        (fun i hi => by obtain rfl := Finset.mem_singleton.mp hi; simpa using hz)
      simp only [Finset.card_singleton, Nat.mul_one] at hc
      by_contra! hn
      have hqmul := Nat.mul_le_mul_left q (show 2 ≤ (up U f {j}).card by omega)
      omega
    by_cases hUV : U ⊆ V
    · have hsmall : U.card ≤ 6 := by
        have h₁ := Finset.card_le_card hUV
        have h₂ := Finset.card_union_le A (A.biUnion (fun j => up U f {j}))
        have h₃ : (A.biUnion (fun j => up U f {j})).card ≤ A.card := by
          calc
            _ ≤ ∑ j ∈ A, (up U f {j}).card := Finset.card_biUnion_le
            _ ≤ ∑ _j ∈ A, 1 := Finset.sum_le_sum hsingle
            _ = _ := by simp
        change U.card ≤ (A ∪ A.biUnion (fun j => up U f {j})).card at h₁
        omega
      let L := fun (Q : Finset I) (a : K) => ∑ i ∈ Q, if i ∈ B a then w a else 0
      have hL (Q : Finset I) (a : K) : L Q a = ((Q ∩ B a).card : ℝ) * w a := by
        change (∑ i ∈ Q, if i ∈ B a then w a else 0) = _
        rw [← Finset.sum_filter]
        have eq : Q.filter (fun i => i ∈ B a) = Q ∩ B a := by ext; simp
        rw [eq]
        simp
      have hc (a : K) : 2 ≤ (B a).card + (A ∩ B a).card := by
        by_cases h : 2 ≤ (B a).card
        · omega
        have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
          (show B a ≠ ∅ from fun he => by have := (hB a).2; simp [he, hz] at this))
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (show (B a).card = 1 by omega)
        have hjB : j ∈ B a := hj ▸ Finset.mem_singleton_self j
        have hjA : j ∈ A := Finset.mem_filter.mpr ⟨(hB a).1 hjB, hj ▸ (hB a).2⟩
        have hh := Finset.card_pos.mpr ⟨j, Finset.mem_inter.mpr ⟨hjA, hjB⟩⟩
        omega
      have hrow (a : K) : 2 * w a ≤ L U a + L A a := by
        rw [hL, hL, Finset.inter_eq_right.mpr (hB a).1, ← add_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc a) (hw a)
      have hbound (Q : Finset I) (hQ : Q ⊆ U) : (∑ a : K, L Q a) ≤ Q.card := by
        change (∑ a : K, ∑ i ∈ Q, if i ∈ B a then w a else 0) ≤ _
        rw [Finset.sum_comm]
        simpa using Finset.sum_le_sum (s := Q) (g := fun _ => (1 : ℝ))
          (fun i hi => hl i (hQ hi))
      rw [Finset.mul_sum]
      apply (Finset.sum_le_sum (fun a _ => hrow a)).trans
      rw [Finset.sum_add_distrib]
      exact (add_le_add (hbound U Finset.Subset.rfl) (hbound A (Finset.filter_subset _ _))).trans
        (by exact_mod_cast (show U.card + A.card ≤ 9 by omega))
    · obtain ⟨i, hiU, hiV⟩ := Finset.not_subset.mp hUV
      have hzi : f {i} = false := by
        cases hv : f {i} with
        | false => rfl
        | true => exact False.elim (hiV (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hiU, hv⟩)))
      choose C hsub ha hdel using fun a => min_row f (B a) (hB a).2
      have hCU (a : K) := (hsub a).trans (hB a).1
      have hgood (a : K) : f (insert i ((C a).erase i)) = true := by
        by_cases hiC : i ∈ C a
        · rw [Finset.insert_erase hiC]
          exact ha a
        rw [Finset.erase_eq_of_notMem hiC]
        cases hv : f (insert i (C a)) with
        | true => rfl
        | false =>
          have huv : i ∈ up U f (C a) :=
            Finset.mem_filter.mpr ⟨hiU, hiC, by simp [hv, ha a]⟩
          have hb := local_budget H (hCU a) (ha a) (hdel a)
          have hp := Finset.card_pos.mpr ⟨i, huv⟩
          have hqmul := Nat.mul_le_mul_left q (show 1 ≤ (up U f (C a)).card by omega)
          have hlt : (C a).card < 2 := by
            by_contra! hn
            have := Nat.mul_le_mul_left p hn
            omega
          have hne := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
            (show C a ≠ ∅ from fun he => by have := ha a; simp [he, hz] at this))
          obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (show (C a).card = 1 by omega)
          have hjC : j ∈ C a := hj ▸ Finset.mem_singleton_self j
          have hjA : j ∈ A := Finset.mem_filter.mpr ⟨hCU a hjC, hj ▸ ha a⟩
          exact False.elim (hiV (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨j, hjA, hj ▸ huv⟩)))
      apply ih (U.erase i) (Finset.erase_ssubset hiU) (fun S => f (insert i S))
        (fun a => (C a).erase i) (restrict_cap H hiU) (by simpa using hzi)
      · intro a
        exact ⟨fun j hj => Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hj).1, hCU a (Finset.mem_erase.mp hj).2⟩, hgood a⟩
      · intro j hj
        apply le_trans _ (hl j (Finset.mem_erase.mp hj).2)
        apply Finset.sum_le_sum
        intro a _
        by_cases h : j ∈ (C a).erase i
        · simp [h, hsub a (Finset.mem_erase.mp h).2]
        · simp only [if_neg h]
          split_ifs <;> first | exact hw a | exact le_rfl

end SmallRatio



end Problem
