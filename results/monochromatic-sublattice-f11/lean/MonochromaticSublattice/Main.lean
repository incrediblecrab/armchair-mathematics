import Mathlib

/-!
# Question 9.3 of Bhattacharjee, Mandal and Bhattacharya (arXiv:2610.02833v1): f(11) ≥ 7

Page 1: "an integer k ≥ 2, a k-colouring of 2^[n] is a map χ : 2^[n] → [k], and a family
ℱ ⊆ 2^[n] is monochromatic if χ is constant on ℱ. [...] it is a sublattice if it is closed under
both union and intersection. [...] f(n) = min_χ max{|ℒ| : ℒ ⊆ 2^[n] is a monochromatic sublattice},
where the first minimum is over all 2-colourings".

Page 25: "Question 9.3. Is f(n) = O(n)? Is f(n) = ⌈(n + 1)/2⌉ for every n?"

We answer the second question: f(11) ≥ 7 > 6 = ⌈12/2⌉. `[n]` is modelled by `Fin n`, `[2]` by
`Fin 2`.

Proof. Suppose a 2-colouring χ of 2^[11] has no monochromatic sublattice with 7 members.
1. Every maximal chain (the prefix sets of an ordering of the 11 points) has 12 members, and every
   one-coloured part of it is a sublattice, so it has exactly 6 members of each colour.
2. Two maximal chains that differ only at D ∪ {x} versus D ∪ {y} then force
   χ(D ∪ {x}) = χ(D ∪ {y}); so χ(A) depends only on |A|.
3. For each of the 4096 colourings of the sizes 0..11 with six sizes of colour 1, an explicit
   sublattice from `lib` (at least 7 members, all sizes of one colour) contradicts the assumption;
   this is checked by `decide +kernel`.
-/

namespace ErdosUlam93

open Finset

/-- A family is a sublattice if it is closed under both union and intersection. -/
def IsSublattice {n : ℕ} (L : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ L, ∀ B ∈ L, A ∪ B ∈ L ∧ A ∩ B ∈ L

/-- A family is monochromatic if `χ` is constant on it. -/
def IsMonochromatic {n : ℕ} (χ : Finset (Fin n) → Fin 2) (L : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ L, ∀ B ∈ L, χ A = χ B

open Classical in
/-- `max{|ℒ| : ℒ ⊆ 2^[n] is a monochromatic sublattice}` for one 2-colouring `χ`. -/
noncomputable def maxMono {n : ℕ} (χ : Finset (Fin n) → Fin 2) : ℕ :=
  ((univ : Finset (Finset (Finset (Fin n)))).filter
    (fun L => IsSublattice L ∧ IsMonochromatic χ L)).sup card

/-- `f(n) = min_χ max{|ℒ| : ℒ ⊆ 2^[n] is a monochromatic sublattice}`, over all 2-colourings. -/
noncomputable def f (n : ℕ) : ℕ := sInf (Set.range (fun χ : Finset (Fin n) → Fin 2 => maxMono χ))

/-- Question 9.3, second question: is `f(n) = ⌈(n + 1)/2⌉` for every `n` (≥ 1)? -/
def Question93 : Prop := ∀ n : ℕ, 1 ≤ n → f n = ⌈((n : ℚ) + 1) / 2⌉₊

/-! ### Maximal chains as prefix sets of a list -/

/-- The set of the first `t` entries of `l`. -/
def pre (l : List (Fin 11)) (t : ℕ) : Finset (Fin 11) := (l.take t).toFinset

theorem pre_mono (l : List (Fin 11)) {s t : ℕ} (h : s ≤ t) : pre l s ⊆ pre l t := by
  intro a ha
  simp only [pre, List.mem_toFinset] at ha ⊢
  exact (List.take_prefix_take_left h).subset ha

theorem card_pre {l : List (Fin 11)} (hl : l.Nodup) (t : ℕ) : (pre l t).card = min t l.length := by
  rw [pre, List.toFinset_card_of_nodup (hl.sublist (List.take_sublist _ _)), List.length_take]

/-- The members of colour `c` of the chain of prefix sets of `l`. -/
def chainPart (χ : Finset (Fin 11) → Fin 2) (l : List (Fin 11)) (c : Fin 2) :
    Finset (Finset (Fin 11)) :=
  ((range 12).filter (fun t => χ (pre l t) = c)).image (pre l)

theorem chainPart_isSublattice (χ : Finset (Fin 11) → Fin 2) (l : List (Fin 11)) (c : Fin 2) :
    IsSublattice (chainPart χ l c) := by
  intro A hA B hB
  simp only [chainPart, mem_image, mem_filter, mem_range] at hA hB
  obtain ⟨s, ⟨hs, hsc⟩, rfl⟩ := hA
  obtain ⟨t, ⟨ht, htc⟩, rfl⟩ := hB
  simp only [chainPart, mem_image, mem_filter, mem_range]
  rcases le_total s t with h | h
  · rw [union_eq_right.mpr (pre_mono l h), inter_eq_left.mpr (pre_mono l h)]
    exact ⟨⟨t, ⟨ht, htc⟩, rfl⟩, ⟨s, ⟨hs, hsc⟩, rfl⟩⟩
  · rw [union_eq_left.mpr (pre_mono l h), inter_eq_right.mpr (pre_mono l h)]
    exact ⟨⟨s, ⟨hs, hsc⟩, rfl⟩, ⟨t, ⟨ht, htc⟩, rfl⟩⟩

theorem chainPart_isMonochromatic (χ : Finset (Fin 11) → Fin 2) (l : List (Fin 11)) (c : Fin 2) :
    IsMonochromatic χ (chainPart χ l c) := by
  intro A hA B hB
  simp only [chainPart, mem_image, mem_filter, mem_range] at hA hB
  obtain ⟨s, ⟨_, hsc⟩, rfl⟩ := hA
  obtain ⟨t, ⟨_, htc⟩, rfl⟩ := hB
  rw [hsc, htc]

theorem card_chainPart (χ : Finset (Fin 11) → Fin 2) {l : List (Fin 11)} (hl : l.Nodup)
    (hlen : l.length = 11) (c : Fin 2) :
    (chainPart χ l c).card = ((range 12).filter (fun t => χ (pre l t) = c)).card := by
  apply card_image_of_injOn
  intro s hs t ht hst
  simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hs ht
  have h1 := card_pre hl s
  have h2 := card_pre hl t
  rw [hst, h2, hlen] at h1
  omega

theorem fin2_ne : ∀ c d : Fin 2, ¬ d = c ↔ d = 1 - c := by decide

/-- Under the assumption, every maximal chain has exactly 6 members of each colour. -/
theorem six (χ : Finset (Fin 11) → Fin 2)
    (hno : ∀ L, IsSublattice L → IsMonochromatic χ L → L.card < 7)
    {l : List (Fin 11)} (hl : l.Nodup) (hlen : l.length = 11) (c : Fin 2) :
    ((range 12).filter (fun t => χ (pre l t) = c)).card = 6 := by
  have hc := hno _ (chainPart_isSublattice χ l c) (chainPart_isMonochromatic χ l c)
  have hc' := hno _ (chainPart_isSublattice χ l (1 - c)) (chainPart_isMonochromatic χ l (1 - c))
  rw [card_chainPart χ hl hlen] at hc hc'
  have hsplit := card_filter_add_card_filter_not (s := range 12)
    (fun t => χ (pre l t) = c)
  have heq : (range 12).filter (fun t => ¬ χ (pre l t) = c) =
      (range 12).filter (fun t => χ (pre l t) = 1 - c) := by
    apply filter_congr
    intro t _
    exact fin2_ne c (χ (pre l t))
  rw [heq, card_range] at hsplit
  omega

/-! ### Swapping two adjacent points of a chain -/

theorem swap_eq (χ : Finset (Fin 11) → Fin 2)
    (hno : ∀ L, IsSublattice L → IsMonochromatic χ L → L.card < 7)
    (D : Finset (Fin 11)) (x y : Fin 11) (hx : x ∉ D) (hy : y ∉ D) (hxy : x ≠ y) :
    χ (insert x D) = χ (insert y D) := by
  classical
  set r : List (Fin 11) := (univ \ insert x (insert y D)).toList with hr
  set k := D.card with hk
  set l1 : List (Fin 11) := D.toList ++ x :: y :: r with hl1
  set l2 : List (Fin 11) := D.toList ++ y :: x :: r with hl2
  have hDl : D.toList.length = k := length_toList D
  have hrmem : ∀ z, z ∈ r ↔ ¬ (z = x ∨ z = y ∨ z ∈ D) := by
    intro z; simp [hr]
  have hnd1 : l1.Nodup := by
    apply List.Nodup.append (nodup_toList D)
    · rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, nodup_toList _⟩
      · simp only [List.mem_cons, hrmem]; tauto
      · simp only [hrmem]; tauto
    · intro a ha hb
      rw [mem_toList] at ha
      simp only [List.mem_cons, hrmem] at hb
      rcases hb with rfl | rfl | hb
      · exact hx ha
      · exact hy ha
      · exact hb (Or.inr (Or.inr ha))
  have hnd2 : l2.Nodup := by
    apply List.Nodup.append (nodup_toList D)
    · rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, nodup_toList _⟩
      · simp only [List.mem_cons, hrmem]; tauto
      · simp only [hrmem]; tauto
    · intro a ha hb
      rw [mem_toList] at ha
      simp only [List.mem_cons, hrmem] at hb
      rcases hb with rfl | rfl | hb
      · exact hy ha
      · exact hx ha
      · exact hb (Or.inr (Or.inr ha))
  have hfin1 : l1.toFinset = univ := by
    ext z; simp only [hl1, List.toFinset_append, List.toFinset_cons, mem_union, mem_insert,
      List.mem_toFinset, mem_toList, hrmem, mem_univ, iff_true]; tauto
  have hfin2 : l2.toFinset = univ := by
    ext z; simp only [hl2, List.toFinset_append, List.toFinset_cons, mem_union, mem_insert,
      List.mem_toFinset, mem_toList, hrmem, mem_univ, iff_true]; tauto
  have hlen1 : l1.length = 11 := by
    rw [← List.toFinset_card_of_nodup hnd1, hfin1, card_univ, Fintype.card_fin]
  have hlen2 : l2.length = 11 := by
    rw [← List.toFinset_card_of_nodup hnd2, hfin2, card_univ, Fintype.card_fin]
  have hk9 : k + 1 < 12 := by
    have h1 : l1.length = k + 2 + r.length := by simp [hl1, hDl]; omega
    omega
  -- the two chains agree except at size k + 1
  have hpre : ∀ t, t ≠ k + 1 → pre l1 t = pre l2 t := by
    intro t ht
    rcases Nat.lt_or_ge t (k + 1) with h | h
    · simp only [pre, hl1, hl2]
      rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
    · obtain ⟨u, rfl⟩ : ∃ u, t = k + 2 + u := ⟨t - (k + 2), by omega⟩
      simp only [pre, hl1, hl2, List.take_append, hDl,
        List.take_of_length_le (show D.toList.length ≤ k + 2 + u by omega)]
      have e : k + 2 + u - k = u + 1 + 1 := by omega
      rw [e]
      ext z
      simp only [List.take_succ_cons, List.toFinset_append, List.toFinset_cons, mem_union,
        mem_insert]
      tauto
  have hx1 : pre l1 (k + 1) = insert x D := by
    simp only [pre, hl1, List.take_append, hDl,
      List.take_of_length_le (show D.toList.length ≤ k + 1 by omega)]
    rw [show k + 1 - k = 0 + 1 by omega]
    ext z
    simp only [List.take_succ_cons, List.take_zero, List.toFinset_append, List.toFinset_cons,
      List.toFinset_nil, mem_union, mem_insert, List.mem_toFinset, mem_toList]
    simp
    tauto
  have hy2 : pre l2 (k + 1) = insert y D := by
    simp only [pre, hl2, List.take_append, hDl,
      List.take_of_length_le (show D.toList.length ≤ k + 1 by omega)]
    rw [show k + 1 - k = 0 + 1 by omega]
    ext z
    simp only [List.take_succ_cons, List.take_zero, List.toFinset_append, List.toFinset_cons,
      List.toFinset_nil, mem_union, mem_insert, List.mem_toFinset, mem_toList]
    simp
    tauto
  have h1 := six χ hno hnd1 hlen1 0
  have h2 := six χ hno hnd2 hlen2 0
  have hkr : k + 1 ∈ range 12 := mem_range.mpr hk9
  rw [card_filter, ← add_sum_erase _ _ hkr] at h1 h2
  have hsum : ∑ t ∈ (range 12).erase (k + 1), (if χ (pre l1 t) = 0 then 1 else 0) =
      ∑ t ∈ (range 12).erase (k + 1), (if χ (pre l2 t) = 0 then 1 else 0) :=
    sum_congr rfl (fun t ht => by rw [hpre t (ne_of_mem_erase ht)])
  rw [hsum, hx1] at h1
  rw [hy2] at h2
  generalize ∑ t ∈ (range 12).erase (k + 1), (if χ (pre l2 t) = 0 then 1 else 0) = S at h1 h2
  generalize χ (insert x D) = u at h1 ⊢
  generalize χ (insert y D) = v at h2 ⊢
  fin_cases u <;> fin_cases v <;> simp_all

/-- Under the assumption, the colour of a set depends only on its size. -/
theorem size_eq (χ : Finset (Fin 11) → Fin 2)
    (hno : ∀ L, IsSublattice L → IsMonochromatic χ L → L.card < 7) :
    ∀ A B : Finset (Fin 11), A.card = B.card → χ A = χ B := by
  suffices H : ∀ m, ∀ A B : Finset (Fin 11), (A \ B).card = m → A.card = B.card → χ A = χ B from
    fun A B h => H _ A B rfl h
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro A B hm hAB
    by_cases hsub : A \ B = ∅
    · have hAB' : A ⊆ B := sdiff_eq_empty_iff_subset.mp hsub
      rw [eq_of_subset_of_card_le hAB' (by omega)]
    · obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hsub
      rw [mem_sdiff] at hx
      have hBA : (B \ A).Nonempty := by
        rw [nonempty_iff_ne_empty]
        intro hBA
        have hBA' : B ⊆ A := sdiff_eq_empty_iff_subset.mp hBA
        have := eq_of_subset_of_card_le hBA' (by omega)
        exact hx.2 (this ▸ hx.1)
      obtain ⟨y, hy⟩ := hBA
      rw [mem_sdiff] at hy
      have hA : A = insert x (A.erase x) := (insert_erase hx.1).symm
      have hstep : χ A = χ (insert y (A.erase x)) := by
        conv_lhs => rw [hA]
        exact swap_eq χ hno (A.erase x) x y (notMem_erase x A)
          (fun h => hy.2 (mem_of_mem_erase h)) (fun e => hx.2 (e ▸ hy.1))
      rw [hstep]
      have hyD : y ∉ A.erase x := fun h => hy.2 (mem_of_mem_erase h)
      have hdiff : insert y (A.erase x) \ B = (A \ B).erase x := by
        ext z
        simp only [mem_sdiff, mem_insert, mem_erase]
        constructor
        · rintro ⟨h | ⟨h1, h2⟩, h3⟩
          · exact absurd (h ▸ hy.1) h3
          · exact ⟨h1, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨Or.inr ⟨h1, h2⟩, h3⟩
      have hmem : x ∈ A \ B := mem_sdiff.mpr hx
      apply ih ((insert y (A.erase x) \ B).card) _ (insert y (A.erase x)) B rfl
      · rw [card_insert_of_notMem hyD, card_erase_of_mem hx.1]
        have : 0 < A.card := card_pos.mpr ⟨x, hx.1⟩
        omega
      · rw [hdiff, card_erase_of_mem hmem]
        have : 0 < (A \ B).card := card_pos.mpr ⟨x, hmem⟩
        omega

/-! ### Sets from bitmasks -/

/-- The subset of `Fin 11` whose indicator is the binary expansion of `a`. -/
def toSet (a : ℕ) : Finset (Fin 11) := univ.filter (fun i => a.testBit i)

theorem toSet_or (a b : ℕ) : toSet (a ||| b) = toSet a ∪ toSet b := by
  ext i; simp [toSet, Nat.testBit_or]

theorem toSet_and (a b : ℕ) : toSet (a &&& b) = toSet a ∩ toSet b := by
  ext i; simp [toSet, Nat.testBit_and]

theorem toSet_injOn {a b : ℕ} (ha : a < 2048) (hb : b < 2048) (h : toSet a = toSet b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 11
  · have := congrArg (fun s => (⟨i, hi⟩ : Fin 11) ∈ s) h
    simpa [toSet] using this
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha (by
        calc (2048 : ℕ) = 2 ^ 11 := by norm_num
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb (by
        calc (2048 : ℕ) = 2 ^ 11 := by norm_num
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-! ### The library of sublattices

Each entry is `(sizes, members)`: the members are bitmasks of subsets of `Fin 11`, and every
member's size lies in `sizes`. Found by a search over Birkhoff representations (block posets);
only the explicit check below matters for the proof. -/

def lib : List (List ℕ × List ℕ) := [
  ([0, 1, 2, 3], [0, 1, 2, 3, 4, 5, 6, 7]),
  ([3, 4, 5, 6], [7, 15, 23, 31, 39, 47, 55, 63]),
  ([1, 4, 7, 10], [1, 15, 113, 127, 897, 911, 1009, 1023]),
  ([2, 4, 6, 8], [3, 15, 51, 63, 195, 207, 243, 255]),
  ([6, 7, 8, 9], [63, 127, 191, 255, 319, 383, 447, 511]),
  ([2, 5, 8, 11], [3, 31, 227, 255, 1795, 1823, 2019, 2047]),
  ([3, 5, 7, 9], [7, 31, 103, 127, 391, 415, 487, 511]),
  ([0, 2, 4, 6], [0, 3, 12, 15, 48, 51, 60, 63]),
  ([1, 2, 3, 4], [1, 3, 5, 7, 9, 11, 13, 15]),
  ([5, 6, 7, 8], [31, 63, 95, 127, 159, 191, 223, 255]),
  ([1, 3, 5, 7], [1, 7, 25, 31, 97, 103, 121, 127]),
  ([0, 3, 6, 9], [0, 7, 56, 63, 448, 455, 504, 511]),
  ([2, 3, 4, 5], [3, 7, 11, 15, 19, 23, 27, 31]),
  ([4, 5, 6, 7], [15, 31, 47, 63, 79, 95, 111, 127]),
  ([4, 6, 8, 10], [15, 63, 207, 255, 783, 831, 975, 1023]),
  ([2, 5, 8, 9, 10], [3, 31, 227, 255, 511, 767, 1023]),
  ([3, 6, 9, 10, 11], [7, 63, 455, 511, 1023, 1535, 2047]),
  ([1, 4, 7, 9, 11], [1, 15, 113, 127, 511, 1663, 2047]),
  ([1, 2, 3, 6, 9], [1, 3, 5, 7, 63, 455, 511]),
  ([2, 3, 4, 7, 10], [3, 7, 11, 15, 127, 911, 1023]),
  ([3, 4, 5, 8, 11], [7, 15, 23, 31, 255, 1823, 2047]),
  ([0, 3, 6, 7, 8], [0, 7, 56, 63, 127, 191, 255]),
  ([7, 8, 9, 10], [127, 255, 383, 511, 639, 767, 895, 1023]),
  ([5, 7, 9, 11], [31, 127, 415, 511, 1567, 1663, 1951, 2047]),
  ([0, 2, 4, 7, 10], [0, 3, 12, 15, 127, 911, 1023]),
  ([1, 4, 7, 8, 9], [1, 15, 113, 127, 255, 383, 511]),
  ([0, 1, 2, 5, 8], [0, 1, 2, 3, 31, 227, 255]),
  ([1, 2, 3, 7, 11], [1, 3, 5, 7, 127, 1927, 2047]),
  ([0, 4, 8, 9, 10], [0, 15, 240, 255, 511, 767, 1023]),
  ([4, 8, 9, 10, 11], [15, 255, 511, 767, 1023, 1535, 2047]),
  ([1, 2, 3, 6, 7, 8], [1, 3, 5, 7, 123, 127, 255]),
  ([2, 3, 4, 7, 8, 9], [3, 7, 11, 15, 247, 255, 511]),
  ([3, 4, 5, 8, 9, 10], [7, 15, 23, 31, 495, 511, 1023]),
  ([0, 1, 2, 6, 7, 8], [0, 1, 2, 3, 125, 127, 255]),
  ([1, 2, 3, 7, 8, 9], [1, 3, 5, 7, 251, 255, 511]),
  ([2, 3, 4, 8, 9, 10], [3, 7, 11, 15, 503, 511, 1023]),
  ([0, 1, 4, 5, 8, 9], [0, 1, 30, 31, 225, 255, 511]),
  ([1, 2, 5, 6, 9, 10], [1, 3, 61, 63, 451, 511, 1023]),
  ([0, 2, 4, 5, 7, 9], [0, 3, 12, 15, 115, 127, 511]),
  ([1, 3, 5, 6, 8, 10], [1, 7, 25, 31, 231, 255, 1023]),
  ([2, 4, 6, 7, 9, 11], [3, 15, 51, 63, 463, 511, 2047]),
  ([0, 1, 2, 5, 6, 10], [0, 1, 2, 3, 61, 63, 1023]),
  ([1, 5, 6, 9, 10, 11], [1, 31, 481, 511, 543, 1023, 2047]),
  ([1, 2, 3, 5, 6, 8], [1, 3, 5, 7, 59, 63, 255]),
  ([2, 3, 4, 6, 7, 9], [3, 7, 11, 15, 119, 127, 511]),
  ([3, 4, 5, 7, 8, 10], [7, 15, 23, 31, 239, 255, 1023]),
  ([0, 1, 2, 5, 6, 9], [0, 1, 2, 3, 61, 63, 511]),
  ([1, 2, 3, 6, 7, 10], [1, 3, 5, 7, 123, 127, 1023]),
  ([2, 3, 4, 7, 8, 11], [3, 7, 11, 15, 247, 255, 2047]),
  ([1, 2, 4, 5, 7, 9], [1, 3, 29, 31, 99, 127, 511]),
  ([0, 1, 4, 5, 8, 11], [0, 1, 30, 31, 225, 255, 2047]),
  ([2, 4, 6, 7, 9, 10], [3, 15, 51, 63, 463, 511, 1023]),
  ([1, 3, 4, 6, 7, 8], [1, 7, 57, 63, 71, 127, 255]),
  ([2, 4, 5, 7, 8, 9], [3, 15, 115, 127, 143, 255, 511]),
  ([3, 5, 6, 8, 9, 10], [7, 31, 231, 255, 287, 511, 1023]),
  ([0, 3, 6, 7, 10, 11], [0, 7, 56, 63, 967, 1023, 2047]),
  ([0, 3, 4, 7, 8, 9], [0, 7, 120, 127, 135, 255, 511]),
  ([1, 4, 5, 8, 9, 10], [1, 15, 241, 255, 271, 511, 1023]),
  ([2, 5, 6, 9, 10, 11], [3, 31, 483, 511, 543, 1023, 2047]),
  ([0, 1, 2, 4, 5, 9], [0, 1, 2, 3, 29, 31, 511]),
  ([1, 2, 3, 5, 6, 10], [1, 3, 5, 7, 59, 63, 1023]),
  ([2, 3, 4, 6, 7, 11], [3, 7, 11, 15, 119, 127, 2047]),
  ([1, 2, 3, 7, 8, 10], [1, 3, 5, 7, 251, 255, 1023]),
  ([2, 3, 4, 8, 9, 11], [3, 7, 11, 15, 503, 511, 2047]),
  ([2, 3, 5, 6, 9, 10], [3, 7, 59, 63, 455, 511, 1023]),
  ([0, 1, 4, 5, 8, 10], [0, 1, 30, 31, 225, 255, 1023]),
  ([1, 2, 5, 6, 9, 11], [1, 3, 61, 63, 451, 511, 2047]),
  ([0, 1, 4, 5, 9, 10], [0, 1, 30, 31, 481, 511, 1023]),
  ([0, 1, 4, 5, 9, 11], [0, 1, 30, 31, 481, 511, 2047]),
  ([0, 2, 4, 5, 7, 11], [0, 3, 12, 15, 115, 127, 2047]),
  ([1, 3, 4, 6, 9, 11], [1, 7, 57, 63, 455, 511, 2047]),
  ([0, 2, 5, 7, 10, 11], [0, 3, 124, 127, 899, 1023, 2047]),
  ([0, 1, 3, 4, 5, 8], [0, 7, 8, 15, 23, 31, 255]),
  ([1, 2, 4, 5, 6, 9], [1, 15, 17, 31, 47, 63, 511]),
  ([2, 3, 5, 6, 7, 10], [3, 31, 35, 63, 95, 127, 1023]),
  ([3, 4, 6, 7, 8, 11], [7, 63, 71, 127, 191, 255, 2047]),
  ([0, 1, 3, 4, 5, 9], [0, 7, 8, 15, 23, 31, 511]),
  ([1, 2, 4, 5, 6, 10], [1, 15, 17, 31, 47, 63, 1023]),
  ([0, 2, 3, 5, 7, 8], [0, 7, 24, 31, 103, 127, 255]),
  ([2, 4, 5, 7, 9, 10], [3, 31, 99, 127, 415, 511, 1023]),
  ([3, 5, 6, 8, 10, 11], [7, 63, 199, 255, 831, 1023, 2047]),
  ([0, 2, 3, 5, 7, 10], [0, 7, 24, 31, 103, 127, 1023]),
  ([1, 3, 4, 6, 8, 11], [1, 15, 49, 63, 207, 255, 2047]),
  ([1, 4, 5, 8, 9, 11], [1, 15, 241, 255, 271, 511, 2047]),
  ([0, 3, 5, 8, 10, 11], [0, 7, 248, 255, 775, 1023, 2047]),
  ([0, 1, 4, 5, 6, 8], [0, 15, 16, 31, 47, 63, 255]),
  ([1, 2, 5, 6, 7, 9], [1, 31, 33, 63, 95, 127, 511]),
  ([0, 1, 4, 5, 6, 9], [0, 15, 16, 31, 47, 63, 511]),
  ([1, 2, 5, 6, 7, 10], [1, 31, 33, 63, 95, 127, 1023]),
  ([0, 1, 4, 5, 6, 10], [0, 15, 16, 31, 47, 63, 1023]),
  ([0, 3, 4, 7, 10, 11], [0, 15, 112, 127, 911, 1023, 2047]),
  ([0, 1, 5, 6, 7, 9], [0, 31, 32, 63, 95, 127, 511]),
  ([1, 2, 6, 7, 8, 10], [1, 63, 65, 127, 191, 255, 1023]),
  ([1, 2, 6, 7, 8, 11], [1, 63, 65, 127, 191, 255, 2047]),
  ([1, 2, 3, 5, 8, 10], [1, 3, 5, 7, 31, 999, 1023]),
  ([2, 3, 4, 6, 9, 11], [3, 7, 11, 15, 63, 1999, 2047]),
  ([0, 1, 2, 5, 7, 10], [0, 1, 2, 3, 31, 995, 1023]),
  ([1, 2, 3, 6, 8, 11], [1, 3, 5, 7, 63, 1991, 2047]),
  ([0, 1, 4, 5, 7, 9], [0, 1, 30, 31, 127, 415, 511]),
  ([1, 2, 5, 6, 8, 10], [1, 3, 61, 63, 255, 831, 1023]),
  ([0, 1, 5, 6, 8, 10], [0, 1, 62, 63, 255, 831, 1023]),
  ([1, 2, 6, 7, 9, 11], [1, 3, 125, 127, 511, 1663, 2047]),
  ([0, 2, 4, 5, 8, 9], [0, 3, 12, 15, 31, 495, 511]),
  ([1, 3, 5, 6, 9, 10], [1, 7, 25, 31, 63, 991, 1023]),
  ([2, 4, 6, 7, 10, 11], [3, 15, 51, 63, 127, 1983, 2047]),
  ([0, 2, 4, 5, 9, 10], [0, 3, 12, 15, 31, 1007, 1023]),
  ([1, 3, 5, 6, 10, 11], [1, 7, 25, 31, 63, 2015, 2047]),
  ([0, 2, 5, 7, 8, 9], [0, 3, 124, 127, 255, 383, 511]),
  ([2, 4, 7, 9, 10, 11], [3, 15, 499, 511, 1023, 1535, 2047]),
  ([0, 3, 5, 8, 9, 10], [0, 7, 248, 255, 511, 767, 1023]),
  ([2, 3, 5, 7, 8, 10], [3, 7, 31, 103, 127, 927, 1023]),
  ([1, 2, 4, 6, 9, 11], [1, 3, 15, 51, 63, 1999, 2047]),
  ([1, 2, 6, 7, 10, 11], [1, 3, 63, 963, 1023, 1087, 2047]),
  ([1, 3, 4, 5, 8, 9], [1, 7, 15, 23, 31, 495, 511]),
  ([2, 4, 5, 6, 9, 10], [3, 15, 31, 47, 63, 991, 1023]),
  ([3, 5, 6, 7, 10, 11], [7, 31, 63, 95, 127, 1983, 2047]),
  ([0, 2, 3, 4, 8, 9], [0, 3, 7, 11, 15, 503, 511]),
  ([1, 3, 4, 5, 9, 10], [1, 7, 15, 23, 31, 1007, 1023]),
  ([2, 4, 5, 6, 10, 11], [3, 15, 31, 47, 63, 2015, 2047]),
  ([1, 3, 4, 7, 8, 11], [1, 7, 15, 247, 255, 1807, 2047]),
  ([0, 2, 3, 7, 8, 9], [0, 3, 127, 131, 255, 383, 511]),
  ([1, 3, 4, 8, 9, 10], [1, 7, 255, 263, 511, 767, 1023]),
  ([0, 3, 4, 5, 7, 8], [0, 7, 15, 23, 31, 239, 255]),
  ([1, 4, 5, 6, 8, 9], [1, 15, 31, 47, 63, 479, 511]),
  ([2, 5, 6, 7, 9, 10], [3, 31, 63, 95, 127, 959, 1023]),
  ([1, 4, 5, 6, 9, 10], [1, 15, 31, 47, 63, 991, 1023]),
  ([2, 5, 6, 7, 10, 11], [3, 31, 63, 95, 127, 1983, 2047]),
  ([1, 5, 6, 7, 9, 10], [1, 31, 63, 95, 127, 959, 1023]),
  ([0, 4, 5, 7, 8, 9], [0, 15, 127, 143, 255, 383, 511]),
  ([1, 5, 6, 8, 9, 10], [1, 31, 255, 287, 511, 767, 1023]),
  ([1, 2, 3, 5, 8, 9], [1, 3, 5, 7, 31, 255, 511]),
  ([2, 3, 4, 6, 9, 10], [3, 7, 11, 15, 63, 511, 1023]),
  ([3, 4, 5, 7, 10, 11], [7, 15, 23, 31, 127, 1023, 2047]),
  ([1, 2, 3, 5, 9, 10], [1, 3, 5, 7, 31, 511, 1023]),
  ([2, 3, 4, 6, 10, 11], [3, 7, 11, 15, 63, 1023, 2047]),
  ([1, 2, 3, 7, 9, 10], [1, 3, 5, 7, 127, 511, 1023]),
  ([0, 2, 4, 5, 8, 10], [0, 3, 12, 15, 31, 255, 1023]),
  ([0, 2, 4, 5, 9, 11], [0, 3, 12, 15, 31, 511, 2047]),
  ([0, 1, 3, 5, 6, 10], [0, 1, 7, 25, 31, 63, 1023]),
  ([1, 2, 4, 6, 9, 10], [1, 3, 15, 51, 63, 511, 1023]),
  ([2, 3, 5, 7, 10, 11], [3, 7, 31, 103, 127, 1023, 2047]),
  ([0, 2, 3, 4, 7, 9], [0, 3, 7, 11, 15, 127, 511]),
  ([1, 3, 4, 5, 8, 10], [1, 7, 15, 23, 31, 255, 1023]),
  ([2, 4, 5, 6, 9, 11], [3, 15, 31, 47, 63, 511, 2047]),
  ([1, 3, 4, 5, 9, 11], [1, 7, 15, 23, 31, 511, 2047]),
  ([0, 3, 4, 5, 7, 10], [0, 7, 15, 23, 31, 127, 1023]),
  ([1, 4, 5, 6, 8, 11], [1, 15, 31, 47, 63, 255, 2047]),
  ([0, 3, 4, 5, 7, 11], [0, 7, 15, 23, 31, 127, 2047]),
  ([1, 4, 5, 6, 9, 11], [1, 15, 31, 47, 63, 511, 2047]),
  ([1, 2, 5, 7, 9, 10], [1, 3, 31, 127, 415, 511, 1023]),
  ([0, 2, 5, 6, 7, 9], [0, 3, 31, 63, 95, 127, 511]),
  ([0, 2, 5, 6, 7, 10], [0, 3, 31, 63, 95, 127, 1023]),
  ([0, 3, 5, 6, 7, 10], [0, 7, 31, 63, 95, 127, 1023]),
  ([1, 4, 6, 7, 8, 11], [1, 15, 63, 127, 191, 255, 2047]),
  ([0, 3, 5, 6, 7, 11], [0, 7, 31, 63, 95, 127, 2047]),
  ([2, 3, 5, 9, 10, 11], [3, 7, 31, 511, 1023, 1535, 2047]),
  ([1, 2, 5, 7, 8, 9], [1, 3, 31, 127, 255, 383, 511]),
  ([2, 3, 6, 8, 9, 10], [3, 7, 63, 255, 511, 767, 1023])]

/-- An entry is a sublattice of at least 7 distinct subsets of `Fin 11` whose sizes lie in `sizes`. -/
def entryOK (e : List ℕ × List ℕ) : Bool :=
  decide (7 ≤ e.2.length) && decide e.2.Nodup &&
    e.2.all (fun a => decide (a < 2048) && decide ((toSet a).card ∈ e.1) &&
      e.2.all (fun b => decide ((a ||| b) ∈ e.2) && decide ((a &&& b) ∈ e.2)))

theorem lib_ok : lib.all entryOK = true := by decide +kernel

/-- All lists of `n` booleans. -/
def allBools : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBools n).flatMap (fun l => [false :: l, true :: l])

theorem mem_allBools : ∀ l : List Bool, l ∈ allBools l.length
  | [] => by simp [allBools]
  | b :: l => by
    simp only [allBools, List.length_cons, List.mem_flatMap]
    exact ⟨l, mem_allBools l, by cases b <;> simp⟩

/-- A colouring of the sizes `0..11` (entry `k` true: colour 1) is covered if it does not have exactly
six sizes of colour 1, or some library entry has all its sizes of one colour. -/
def covered (bs : List Bool) : Bool :=
  bs.count true != 6 ||
    lib.any (fun e => e.1.all (fun s => bs.getD s false) || e.1.all (fun s => !bs.getD s false))

theorem cover_ok : (allBools 12).all covered = true := by decide +kernel

/-! ### Putting it together -/

/-- The standard maximal chain `∅ ⊂ {0} ⊂ {0,1} ⊂ ⋯`. -/
def l0 : List (Fin 11) := List.finRange 11

theorem l0_nodup : l0.Nodup := List.nodup_finRange 11
theorem l0_length : l0.length = 11 := List.length_finRange

theorem count_map_range (g : ℕ → Bool) (n : ℕ) :
    ((List.range n).map g).count true = ((range n).filter (fun t => g t = true)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.count_append, ih, range_add_one, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp)]
      simp [h]
    · simp [h]

/-- Every 2-colouring of `2^[11]` has a monochromatic sublattice with at least 7 members. -/
theorem exists_big (χ : Finset (Fin 11) → Fin 2) :
    ∃ L, IsSublattice L ∧ IsMonochromatic χ L ∧ 7 ≤ L.card := by
  by_contra hno'
  have hno : ∀ L, IsSublattice L → IsMonochromatic χ L → L.card < 7 := by
    intro L h1 h2; by_contra h3; exact hno' ⟨L, h1, h2, by omega⟩
  have hsize := size_eq χ hno
  set bs : List Bool := (List.range 12).map (fun t => decide (χ (pre l0 t) = 1)) with hbs
  have hlen : bs.length = 12 := by simp [bs]
  have hcount : bs.count true = 6 := by
    rw [hbs, count_map_range]
    simpa using six χ hno l0_nodup l0_length 1
  have hcov := cover_ok
  rw [List.all_eq_true] at hcov
  have hc := hcov bs (hlen ▸ mem_allBools bs)
  simp only [covered, hcount, bne_self_eq_false, Bool.false_or, List.any_eq_true,
    Bool.or_eq_true] at hc
  obtain ⟨e, he, hb⟩ := hc
  have hok : entryOK e = true := List.all_eq_true.mp lib_ok e he
  simp only [entryOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨h7, hnd⟩, hmem⟩ := hok
  -- the colour of a set is read off from `bs` at its size
  have hcol : ∀ A : Finset (Fin 11), bs.getD A.card false = decide (χ A = 1) := by
    intro A
    have hA : A.card ≤ 11 := by simpa using card_le_univ A
    have hpre : (pre l0 A.card).card = A.card := by rw [card_pre l0_nodup, l0_length]; omega
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp only [bs, List.getElem_map, List.getElem_range]
    rw [hsize _ _ hpre]
  let F : Finset (Finset (Fin 11)) := (e.2.map toSet).toFinset
  have hF : IsSublattice F := by
    intro A hA B hB
    simp only [F, List.mem_toFinset, List.mem_map] at hA hB ⊢
    obtain ⟨a, ha, rfl⟩ := hA
    obtain ⟨b, hb', rfl⟩ := hB
    have := (hmem a ha).2 b hb'
    exact ⟨⟨a ||| b, this.1, toSet_or a b⟩, ⟨a &&& b, this.2, toSet_and a b⟩⟩
  have hFc : 7 ≤ F.card := by
    rw [List.toFinset_card_of_nodup, List.length_map]
    · exact h7
    · apply List.Nodup.map_on _ hnd
      intro a ha b hb' hab
      exact toSet_injOn (hmem a ha).1.1 (hmem b hb').1.1 hab
  have hFm : IsMonochromatic χ F := by
    intro A hA B hB
    simp only [F, List.mem_toFinset, List.mem_map] at hA hB
    obtain ⟨a, ha, rfl⟩ := hA
    obtain ⟨b, hb', rfl⟩ := hB
    have hsa := (hmem a ha).1.2
    have hsb := (hmem b hb').1.2
    have key : decide (χ (toSet a) = 1) = decide (χ (toSet b) = 1) := by
      rw [← hcol, ← hcol]
      rcases hb with hb | hb
      · rw [List.all_eq_true] at hb
        rw [hb _ hsa, hb _ hsb]
      · rw [List.all_eq_true] at hb
        have h1 := hb _ hsa
        have h2 := hb _ hsb
        simp only [Bool.not_eq_true'] at h1 h2
        rw [h1, h2]
    generalize χ (toSet a) = u at key
    generalize χ (toSet b) = v at key
    fin_cases u <;> fin_cases v <;> simp_all
  exact absurd (hno F hF hFm) (by omega)

/-- `f(11) ≥ 7`. -/
theorem seven_le_f : 7 ≤ f 11 := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨χ, rfl⟩
  obtain ⟨L, h1, h2, h3⟩ := exists_big χ
  classical
  refine h3.trans (Finset.le_sup (f := card) ?_)
  simp [h1, h2]

/-- The answer to the second question of Question 9.3 is no: `f(11) ≠ ⌈12/2⌉ = 6`. -/
theorem not_question93 : ¬ Question93 := by
  intro h
  have h11 := h 11 (by norm_num)
  have h7 := seven_le_f
  have e : ⌈(((11 : ℕ) : ℚ) + 1) / 2⌉₊ = 6 := by
    rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  rw [h11, e] at h7
  omega

end ErdosUlam93
