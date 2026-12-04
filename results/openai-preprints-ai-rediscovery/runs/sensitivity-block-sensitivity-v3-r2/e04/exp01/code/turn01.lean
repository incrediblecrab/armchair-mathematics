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

open scoped BigOperators

theorem sc_sum_indicator {α : Type} (s : Finset α) (Q : α → Prop)
    [DecidablePred Q] :
    (∑ i ∈ s, if Q i then (1 : ℕ) else 0) = (s.filter Q).card := by
  rw [← Finset.sum_filter]
  simp

theorem sc_rejecting_charge {K T J : Type} [Fintype K] [DecidableEq J]
    (c : K → T) (B N : T → Finset J) (a b : J → ℕ) (p q : ℕ)
    (hpos : ∀ k, (B (c k)).Nonempty)
    (hsep : ∀ k l, c k ≠ c l →
      2 ≤ (N (c k) ∩ B (c l)).card + (N (c l) ∩ B (c k)).card)
    (hload : ∀ j, (Finset.univ.filter (fun k => j ∈ B (c k))).card ≤ a j * b j)
    (ha : ∀ k, ∀ j ∈ B (c k), a j ≤ p)
    (hb : ∀ k, ∀ j ∈ N (c k), b j ≤ p)
    (hrow : ∀ k, (∑ j ∈ B (c k), b j) + (∑ j ∈ N (c k), a j) ≤ q) :
    Fintype.card K ≤ p * q := by
  classical
  let e (k l : K) : ℕ := if c k = c l then 1 else 0
  let d (k l : K) : ℕ := (N (c k) ∩ B (c l)).card
  let R (k l : K) : ℕ := e k l + d k l
  have hp (k l : K) : 2 ≤ R k l + R l k := by
    by_cases h : c k = c l
    · simp only [R, e, if_pos h, if_pos h.symm]
      omega
    · have h' := hsep k l h
      change 2 ≤ d k l + d l k at h'
      simpa only [R, e, if_neg h, if_neg (Ne.symm h), zero_add] using h'
  have he (k : K) : (∑ l : K, e k l) ≤ p * ∑ j ∈ B (c k), b j := by
    obtain ⟨i, hi⟩ := hpos k
    calc
      (∑ l : K, e k l) = (Finset.univ.filter (fun l : K => c k = c l)).card :=
        sc_sum_indicator _ _
      _ ≤ (Finset.univ.filter (fun l : K => i ∈ B (c l))).card := by
        apply Finset.card_le_card
        intro l hl
        have hkl := (Finset.mem_filter.mp hl).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkl ▸ hi⟩
      _ ≤ a i * b i := hload i
      _ ≤ p * ∑ j ∈ B (c k), b j :=
        Nat.mul_le_mul (ha k i hi) (Finset.single_le_sum (fun j _ => Nat.zero_le (b j)) hi)
  have hd (k l : K) :
      d k l = ∑ j ∈ N (c k), if j ∈ B (c l) then 1 else 0 := by
    rw [sc_sum_indicator]
    apply congrArg Finset.card
    ext j
    simp
  have hc (k : K) : (∑ l : K, d k l) ≤ p * ∑ j ∈ N (c k), a j := by
    calc
      (∑ l : K, d k l) =
          ∑ l : K, ∑ j ∈ N (c k), if j ∈ B (c l) then 1 else 0 :=
        Finset.sum_congr rfl fun l _ => hd k l
      _ = ∑ j ∈ N (c k), ∑ l : K, if j ∈ B (c l) then 1 else 0 :=
        Finset.sum_comm
      _ ≤ ∑ j ∈ N (c k), a j * p := by
        apply Finset.sum_le_sum
        intro j hj
        rw [sc_sum_indicator]
        exact (hload j).trans (Nat.mul_le_mul_left _ (hb k j hj))
      _ = p * ∑ j ∈ N (c k), a j := by rw [← Finset.sum_mul, Nat.mul_comm]
  have hr (k : K) : (∑ l : K, R k l) ≤ p * q := by
    change (∑ l : K, (e k l + d k l)) ≤ _
    rw [Finset.sum_add_distrib]
    exact (add_le_add (he k) (hc k)).trans
      (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left p (hrow k))
  have htotal :
      (∑ k : K, ∑ l : K, (2 : ℕ)) ≤ ∑ k : K, ∑ l : K, (R k l + R l k) :=
    Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hp k l
  have hswap : (∑ k : K, ∑ l : K, R l k) = ∑ k : K, ∑ l : K, R k l :=
    Finset.sum_comm
  simp only [Finset.sum_add_distrib] at htotal
  rw [hswap] at htotal
  have hu : (∑ k : K, ∑ l : K, R k l) ≤ ∑ _k : K, p * q :=
    Finset.sum_le_sum fun k _ => hr k
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htotal hu
  by_contra! h
  have hlt := Nat.mul_lt_mul_of_pos_left h (by omega : 0 < Fintype.card K)
  nlinarith only [htotal, hu, hlt]



end Problem
