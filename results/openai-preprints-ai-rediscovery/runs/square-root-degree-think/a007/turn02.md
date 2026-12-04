```lean
namespace ThreeHeavySearch

abbrev Heavy := Fin 3
abbrev Slice := Cube Heavy → Bool

def spin (b : Bool) : ℤ := if b then -1 else 1

def cubic (v : Slice) : ℤ :=
  ∑ x : Cube Heavy, spin (v x) * ∏ i, spin (x i)

def pairNumerator (v : Slice) (j : Heavy) : ℤ :=
  ∑ x : Cube Heavy, spin (v x) * ∏ i ∈ Finset.univ.erase j, spin (x i)

def link (v : Slice) (j : Heavy) : ℤ := pairNumerator v j / 4

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem slice_law : ∀ v : Slice, cubic v = 0 →
    (∀ j, pairNumerator v j = 4 * link v j ∧ -2 ≤ link v j ∧ link v j ≤ 2) ∧
    (∀ j k, j ≠ k → (link v j = -2 ∨ link v j = 2) → link v k = 0) := by
  decide +kernel

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

def atSet (u : Finset κ) : Cube κ := fun i => decide (i ∈ u)

private theorem average_instance {α : Type*} (I J : Fintype α) (g : α → ℝ) :
    @average α I g = @average α J g := by
  rw [Subsingleton.elim I J]

private theorem inversion (g : Cube κ → ℝ) (x : Cube κ) :
    (∑ s, fourierCoeff g s * character s x) = g x := by
  classical
  let c : ℝ := Fintype.card (Cube κ)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube κ)).ne'
  have localCoeff (s : Finset κ) :
      fourierCoeff g s = average (fun y : Cube κ => g y * character s y) := by
    unfold fourierCoeff
    exact average_instance _ _ _
  have kernel (y : Cube κ) :
      (∑ s : Finset κ, character s y * character s x) = if y = x then c else 0 := by
    calc
      _ = ∑ s ∈ (Finset.univ : Finset κ).powerset,
            ∏ i ∈ s, (sign (y i) * sign (x i)) := by
              simp [character, Finset.prod_mul_distrib]
      _ = ∏ i, (1 + sign (y i) * sign (x i)) := by rw [Finset.prod_one_add]
      _ = _ := by
        split_ifs with h
        · subst y
          have bit (b : Bool) : 1 + sign b * sign b = 2 := by
            cases b <;> norm_num [sign]
          simp [bit, c, Cube, Fintype.card_pi]
        · obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
            by_contra! hh
            exact h (funext hh)
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          cases hy : y i <;> cases hx : x i <;> simp_all [sign]
  calc
    _ = c⁻¹ * ∑ s : Finset κ, ∑ y : Cube κ,
          g y * (character s y * character s x) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro s _
            simp only [localCoeff, average, c, mul_assoc, Finset.sum_mul]
    _ = c⁻¹ * ∑ y : Cube κ, g y * ∑ s : Finset κ,
          character s y * character s x := by
            congr 1
            rw [Finset.sum_comm]
            simp only [Finset.mul_sum]
    _ = c⁻¹ * (g x * c) := by simp [kernel, mul_ite]
    _ = _ := by field_simp

private theorem affine_bits (g : Cube κ → ℤ)
    (hd : fourierDegree (fun x => (g x : ℝ)) ≤ 1) (u : Finset κ) :
    g (atSet u) = g (atSet ∅) + ∑ i ∈ u, (g (atSet {i}) - g (atSet ∅)) := by
  classical
  let G (x : Cube κ) : ℝ := g x
  have row (s : Finset κ) :
      fourierCoeff G s * character s (atSet u) =
        fourierCoeff G s * character s (atSet ∅) +
        ∑ i ∈ u, (fourierCoeff G s * character s (atSet {i}) -
          fourierCoeff G s * character s (atSet ∅)) := by
    by_cases hz : fourierCoeff G s = 0
    · simp [hz]
    have hc : s.card ≤ fourierDegree G := by
      unfold fourierDegree
      apply Finset.le_sup
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
    have hc' : s.card ≤ 1 := hc.trans hd
    by_cases he : s = ∅
    · simp [he, character]
    have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
    have term (i : κ) :
        fourierCoeff G {j} * character {j} (atSet {i}) -
          fourierCoeff G {j} * character {j} (atSet ∅) =
        if i = j then -(2 * fourierCoeff G {j}) else 0 := by
      by_cases hij : i = j
      · subst i
        simp [character, atSet, sign]; ring
      · simp [character, atSet, sign, hij]
    simp only [term]
    by_cases hj : j ∈ u <;> simp [character, atSet, sign, hj] <;> ring
  have realEq : G (atSet u) = G (atSet ∅) +
      ∑ i ∈ u, (G (atSet {i}) - G (atSet ∅)) := by
    calc
      _ = ∑ s, fourierCoeff G s * character s (atSet u) := (inversion G _).symm
      _ = _ := Finset.sum_congr rfl (fun s _ => row s)
      _ = _ := by
        simp only [Finset.sum_add_distrib, inversion]
        congr 1
        rw [Finset.sum_comm]
        simp only [Finset.sum_sub_distrib, inversion]
  dsimp only [G] at realEq
  exact_mod_cast realEq

theorem six_light_pair_atlas (f : Cube κ → Slice)
    (hH : ∀ x, cubic (f x) = 0)
    (hL : ∀ j, fourierDegree (fun x => (link (f x) j : ℝ)) ≤ 1) :
    ∃ s : Finset κ, s.card ≤ 6 ∧ ∀ (u : Finset κ) (j : Heavy),
      pairNumerator (f (atSet u)) j =
        4 * (link (f (atSet ∅)) j +
          ∑ i ∈ u ∩ s, (link (f (atSet {i})) j - link (f (atSet ∅)) j)) := by
  classical
  let v (u : Finset κ) (j : Heavy) := link (f (atSet u)) j
  let w (j : Heavy) (i : κ) := v {i} j - v ∅ j
  let T (j : Heavy) := Finset.univ.filter (fun i => w j i ≠ 0)
  let pos (j : Heavy) := Finset.univ.filter (fun i => 0 < w j i)
  let neg (j : Heavy) := Finset.univ.filter (fun i => w j i < 0)
  have aff (j : Heavy) (u : Finset κ) : v u j = v ∅ j + ∑ i ∈ u, w j i :=
    affine_bits (fun x => link (f x) j) (hL j) u
  have bounds (u : Finset κ) (j : Heavy) : -2 ≤ v u j ∧ v u j ≤ 2 :=
    ((slice_law _ (hH (atSet u))).1 j).2
  have pure (u : Finset κ) (j k : Heavy) (hjk : j ≠ k)
      (hs : v u j = -2 ∨ v u j = 2) : v u k = 0 :=
    (slice_law _ (hH (atSet u))).2 j k hjk hs
  have width (j : Heavy) : ((T j).card : ℤ) ≤ v (pos j) j - v (neg j) j := by
    have count : ((T j).card : ℤ) =
        ∑ i : κ, (if w j i ≠ 0 then (1 : ℤ) else 0) := by
      calc
        _ = ∑ _i ∈ T j, (1 : ℤ) := by simp
        _ = _ := by simp only [T, Finset.sum_filter]
    have comparison :
        (∑ i : κ, (if w j i ≠ 0 then (1 : ℤ) else 0)) ≤
        ∑ i : κ, ((if 0 < w j i then w j i else 0) -
          (if w j i < 0 then w j i else 0)) := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs <;> omega
    rw [Finset.sum_sub_distrib] at comparison
    rw [count, aff j (pos j), aff j (neg j)]
    simp only [pos, neg, Finset.sum_filter]
    linarith only [comparison]
  have small (j : Heavy) : (T j).card ≤ 4 := by
    have := width j
    have := (bounds (pos j) j).2
    have := (bounds (neg j) j).1
    omega
  have atlas : ∃ s : Finset κ, s.card ≤ 6 ∧ ∀ j, T j ⊆ s := by
    by_cases large : ∃ j, 3 ≤ (T j).card
    · obtain ⟨j, hj⟩ := large
      obtain ⟨u, hu, sat⟩ : ∃ u : Finset κ, u ⊆ T j ∧
          (v u j = -2 ∨ v u j = 2) := by
        by_cases hit : v (pos j) j = 2
        · refine ⟨pos j, ?_, Or.inr hit⟩
          intro i hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.ne'⟩
        · refine ⟨neg j, ?_, Or.inl ?_⟩
          · intro i hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.ne⟩
          · have := width j
            have := bounds (pos j) j
            have := bounds (neg j) j
            omega
      refine ⟨T j, (small j).trans (by decide), ?_⟩
      intro k i hki
      by_contra hout
      have hnot : i ∉ u := fun hi => hout (hu hi)
      have hzero : w j i = 0 := by simpa [T] using hout
      have step (l : Heavy) : v (insert i u) l = v u l + w l i := by
        rw [aff l (insert i u), aff l u, Finset.sum_insert hnot]
        ring
      have hjk : j ≠ k := fun h => hout (h ▸ hki)
      have sat' : v (insert i u) j = -2 ∨ v (insert i u) j = 2 := by
        simpa only [step j, hzero, add_zero] using sat
      have z₀ := pure u j k hjk sat
      have z₁ := pure (insert i u) j k hjk sat'
      have hn : w k i ≠ 0 := (Finset.mem_filter.mp hki).2
      have := step k
      omega
    · have htwo (j : Heavy) : (T j).card ≤ 2 := by
        by_contra! hn
        exact large ⟨j, by omega⟩
      refine ⟨T 0 ∪ T 1 ∪ T 2, ?_, ?_⟩
      · have h₁ := Finset.card_union_le (T 0) (T 1)
        have h₂ := Finset.card_union_le (T 0 ∪ T 1) (T 2)
        have := htwo 0
        have := htwo 1
        have := htwo 2
        omega
      · intro j i hi
        have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
        rcases hj with rfl | rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hi)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hi)
        · exact Finset.mem_union_right _ hi
  obtain ⟨s, hs, cover⟩ := atlas
  refine ⟨s, hs, ?_⟩
  intro u j
  rw [((slice_law _ (hH (atSet u))).1 j).1]
  change 4 * v u j = 4 * (v ∅ j + ∑ i ∈ u ∩ s, w j i)
  rw [aff j u]
  congr 2
  symm
  apply Finset.sum_subset Finset.inter_subset_left
  intro i hi hmiss
  by_contra hn
  exact hmiss (Finset.mem_inter.mpr ⟨hi, cover j (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hn⟩)⟩)

def score (w : ℤ) (v : Slice) : ℤ :=
  3 * (∑ x : Cube Heavy, spin (v x) * ∑ i, spin (x i)) +
  2 * w * ∑ x : Cube Heavy, spin (v x)

private def envelope (w : ℤ) (h : Heavy → ℤ) : ℤ :=
  match (Finset.univ.filter fun j => h j ≠ 0).card with
  | 0 => 18 + 2*w^2
  | 1 => 27 + w^2
  | 2 => 18
  | _ => -6*w*∏ j, h j

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem slice_envelope : ∀ v : Slice, cubic v = 0 →
    (∀ j, -1 ≤ link v j ∧ link v j ≤ 1) → ∀ i : Fin 19,
    6 * score ((i.val : ℤ)-9) v ≤ 8 * envelope ((i.val : ℤ)-9) (link v) := by
  decide +kernel

def pairProfile (p t : Cube Heavy) (j : Heavy) : ℤ :=
  if p j then spin (t j) else 0

def lightWeight (a b p t z : Cube Heavy) : ℤ :=
  (∑ j, (spin (a j) + spin (b j) * (if p j then 1 else -1)) * spin (t j)) +
  ∑ j, spin (z j)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem light_range : ∀ a b p t z : Cube Heavy,
    -9 ≤ lightWeight a b p t z ∧ lightWeight a b p t z ≤ 9 := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem envelope_cap : ∀ a b : Cube Heavy,
    (∑ p, ∑ t, ∑ z, envelope (lightWeight a b p t z) (pairProfile p t)) ≤ 13824 := by
  decide +kernel

/-- Each of the three heavy pairs has a separate pair of light bits. In
pair `j`, `t j` gives the first oriented sign and `p j` indicates whether
the two oriented signs agree. `a,b` undo arbitrary input reflections when
computing the light singleton objective. Even with unrestricted dependence
of the slices on the three spare light bits `z`, the normalized weighted
gain is at most `9/2`, below `sqrt 22`. -/
theorem six_disjoint_obstruction (a b : Cube Heavy)
    (f : Cube Heavy → Cube Heavy → Cube Heavy → Slice)
    (hH : ∀ p t z, cubic (f p t z) = 0)
    (hpair : ∀ p t z j, link (f p t z) j = pairProfile p t j) :
    2 * (∑ p, ∑ t, ∑ z, score (lightWeight a b p t z) (f p t z)) ≤ 9 * 4096 := by
  have each (p t z : Cube Heavy) :
      6 * score (lightWeight a b p t z) (f p t z) ≤
      8 * envelope (lightWeight a b p t z) (pairProfile p t) := by
    let w := lightWeight a b p t z
    have hw : -9 ≤ w ∧ w ≤ 9 := light_range a b p t z
    let i : Fin 19 := ⟨(w+9).toNat, by omega⟩
    have hi : (i.val : ℤ)-9 = w := by dsimp [i]; omega
    have h := slice_envelope (f p t z) (hH p t z) (fun j => by
      rw [hpair p t z j]
      unfold pairProfile
      cases p j <;> cases t j <;> decide) i
    rwa [hi, show link (f p t z) = pairProfile p t from funext (hpair p t z)] at h
  have hs : (∑ p, ∑ t, ∑ z, 6 * score (lightWeight a b p t z) (f p t z)) ≤
      ∑ p, ∑ t, ∑ z, 8 * envelope (lightWeight a b p t z) (pairProfile p t) :=
    Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun t _ =>
      Finset.sum_le_sum fun z _ => each p t z
  simp only [← Finset.mul_sum] at hs
  have cap := envelope_cap a b
  omega

end ThreeHeavySearch
```
