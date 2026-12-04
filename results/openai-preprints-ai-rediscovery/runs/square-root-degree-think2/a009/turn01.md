```lean
namespace FaceSpectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def weight (F : Finset ι) (x : Cube ι) : ℕ :=
  (F.filter (fun i => x i = true)).card

def pin (u : Finset ι) (z : Cube ι) (f : Cube ι → ℝ) (x : Cube ι) : ℝ :=
  if ∀ i ∈ u, x i = z i then f x else 0

/-- Coordinates outside `F ∪ T` are pinned to `z`. The coordinates in `F`
are grouped by Hamming weight; those in `T` are summed with their parity sign.
Thus `T = ∅` gives ordinary face shells, and `T = {i}` gives pivot shells. -/
noncomputable def shell (f : Cube ι → ℝ) (F T : Finset ι) (z : Cube ι) (k : ℕ) : ℝ :=
  ∑ x, if weight F x = k then pin (F ∪ T)ᶜ z f x * character T x else 0

private noncomputable def raw (g : Cube ι → ℝ) (s : Finset ι) : ℝ :=
  ∑ x, g x * character s x

private def toggle (i : ι) (s : Finset ι) : Finset ι :=
  if i ∈ s then s.erase i else insert i s

private theorem mul_ch (i : ι) (s : Finset ι) (x : Cube ι) :
    sign (x i) * character s x = character (toggle i s) x := by
  by_cases hi : i ∈ s
  · rw [toggle, if_pos hi, ch_split hi x, ← mul_assoc, pack_sign_sq, one_mul]
  · rw [toggle, if_neg hi, ch_ins hi x]

private theorem raw_high (f : Cube ι → ℝ) (s : Finset ι)
    (hd : fourierDegree f < s.card) : raw f s = 0 := by
  have hz : fourierCoeff f s = 0 := by
    by_contra hn
    have hle : s.card ≤ fourierDegree f :=
      Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
    exact (Nat.not_lt_of_ge hle) hd
  rw [coeffAvg (inferInstance : Fintype (Cube ι)), average] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by positivity)

private theorem raw_affine (g : Cube ι → ℝ) (s u : Finset ι) (c : ℝ) (w : ι → ℝ) :
    raw (fun x => (c + ∑ i ∈ u, w i * sign (x i)) * g x) s =
      c * raw g s + ∑ i ∈ u, w i * raw g (toggle i s) := by
  calc
    _ = ∑ x : Cube ι, (c * (g x * character s x) +
        ∑ i ∈ u, w i * (g x * character (toggle i s) x)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [add_mul, add_mul]
      apply congrArg₂ (· + ·)
      · ring
      · simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [← mul_ch]
        ring
    _ = (∑ x, c * (g x * character s x)) +
        ∑ i ∈ u, ∑ x, w i * (g x * character (toggle i s) x) := by
      rw [Finset.sum_add_distrib]
      exact congrArg (fun b : ℝ => (∑ x, c * (g x * character s x)) + b) Finset.sum_comm
    _ = _ := by simp only [raw, Finset.mul_sum]

private theorem pin_high (f : Cube ι → ℝ) (z : Cube ι) (u s : Finset ι)
    (hus : Disjoint u s) (hd : fourierDegree f < s.card) :
    raw (pin u z f) s = 0 := by
  induction u using Finset.induction_on generalizing s with
  | empty => simpa [pin] using raw_high f s hd
  | @insert j u hj ih =>
    have hjs : j ∉ s := fun h =>
      Finset.disjoint_left.mp hus (Finset.mem_insert_self _ _) h
    have hu : Disjoint u s := Finset.disjoint_left.mpr fun i hi hs =>
      Finset.disjoint_left.mp hus (Finset.mem_insert_of_mem hi) hs
    have hu' : Disjoint u (insert j s) := by
      apply Finset.disjoint_left.mpr
      intro i hi h
      rcases Finset.mem_insert.mp h with e | e
      · exact hj (e ▸ hi)
      · exact Finset.disjoint_left.mp hu hi e
    have he : pin (insert j u) z f = fun x =>
        ((1 / 2 : ℝ) + ∑ i ∈ ({j} : Finset ι), (sign (z i) / 2) * sign (x i)) *
          pin u z f x := by
      funext x
      cases hx : x j <;> cases hz : z j <;>
        norm_num [pin, Finset.forall_mem_insert, hx, hz, sign]
    have h₀ := ih s hu hd
    have h₁ := ih (insert j s) hu'
      (hd.trans_le (Finset.card_le_card (Finset.subset_insert j s)))
    rw [he, raw_affine]
    simp [toggle, hjs, h₀, h₁]

private theorem wt_ins {F : Finset ι} {i : ι} (hi : i ∉ F) (x : Cube ι) :
    weight (insert i F) x = if x i then weight F x + 1 else weight F x := by
  cases h : x i <;> simp [weight, Finset.filter_insert, h, hi]

private theorem weight_aff (F : Finset ι) (a : ℝ) (x : Cube ι) :
    (weight F x : ℝ) - a =
      ((F.card : ℝ) / 2 - a) + ∑ i ∈ F, (-1 / 2 : ℝ) * sign (x i) := by
  induction F using Finset.induction_on with
  | empty => simp [weight]
  | @insert i F hi ih =>
    rw [wt_ins hi x, Finset.card_insert_of_notMem hi, Finset.sum_insert hi]
    cases h : x i <;> norm_num [h, sign] <;> linarith only [ih]

private theorem char_weight (F : Finset ι) (x : Cube ι) :
    character F x = (-1 : ℝ) ^ weight F x := by
  induction F using Finset.induction_on with
  | empty => simp [character, weight]
  | @insert i F hi ih =>
    rw [ch_ins hi x, ih, wt_ins hi x]
    cases h : x i <;> simp [h, sign, pow_succ]

private theorem root_high (f : Cube ι → ℝ) (z : Cube ι) (F U : Finset ι)
    (hFU : F ⊆ U) (a : ℕ → ℝ) (K : Finset ℕ) (s : Finset ι) (hs : s ⊆ U)
    (hd : fourierDegree f + K.card < s.card) :
    raw (fun x => (∏ j ∈ K, ((weight F x : ℝ) - a j)) * pin Uᶜ z f x) s = 0 := by
  induction K using Finset.induction_on generalizing s with
  | empty =>
    have hdis : Disjoint Uᶜ s := Finset.disjoint_left.mpr fun i hi his =>
      (Finset.mem_compl.mp hi) (hs his)
    simpa only [Finset.prod_empty, one_mul] using
      pin_high f z Uᶜ s hdis (by simpa using hd)
  | @insert j K hj ih =>
    rw [Finset.card_insert_of_notMem hj] at hd
    let g (x : Cube ι) := (∏ t ∈ K, ((weight F x : ℝ) - a t)) * pin Uᶜ z f x
    have he : (fun x : Cube ι =>
        (∏ t ∈ insert j K, ((weight F x : ℝ) - a t)) * pin Uᶜ z f x) =
        fun x => (((F.card : ℝ) / 2 - a j) +
          ∑ i ∈ F, (-1 / 2 : ℝ) * sign (x i)) * g x := by
      funext x
      rw [Finset.prod_insert hj, ← weight_aff F (a j) x]
      exact mul_assoc _ _ _
    have h₀ : raw g s = 0 := ih s hs (by omega)
    rw [he, raw_affine, h₀, mul_zero, zero_add]
    apply Finset.sum_eq_zero
    intro i hi
    have hz : raw g (toggle i s) = 0 := by
      by_cases q : i ∈ s
      · rw [toggle, if_pos q]
        apply ih _ ((Finset.erase_subset i s).trans hs)
        have := Finset.card_erase_add_one q
        omega
      · rw [toggle, if_neg q]
        apply ih
        · intro b hb
          rcases Finset.mem_insert.mp hb with e | e
          · exact e ▸ hFU hi
          · exact hs e
        · rw [Finset.card_insert_of_notMem q]
          omega
    rw [hz, mul_zero]

/-- Every parity-twisted row annihilates products of fewer than
`(F ∪ T).card - fourierDegree f` linear factors, with arbitrary real roots. -/
theorem face_shell_moment (f : Cube ι → ℝ) (F T : Finset ι) (z : Cube ι)
    (hFT : Disjoint F T) (K : Finset ℕ) (a : ℕ → ℝ)
    (hd : fourierDegree f + K.card < (F ∪ T).card) :
    (∑ k ∈ Finset.range (F.card + 1),
      ((∏ j ∈ K, ((k : ℝ) - a j)) * (-1 : ℝ)^k) * shell f F T z k) = 0 := by
  let h (k : ℕ) := (∏ j ∈ K, ((k : ℝ) - a j)) * (-1 : ℝ)^k
  have hw (x : Cube ι) : weight F x ∈ Finset.range (F.card + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le _ _))
  have split (x : Cube ι) : character (F ∪ T) x =
      (-1 : ℝ) ^ weight F x * character T x := by
    rw [← char_weight]
    exact Finset.prod_union hFT
  calc
    _ = ∑ k ∈ Finset.range (F.card + 1), ∑ x : Cube ι,
        if weight F x = k then h (weight F x) *
          (pin (F ∪ T)ᶜ z f x * character T x) else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      rw [shell, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      by_cases e : weight F x = k <;> simp [h, e]
    _ = ∑ x : Cube ι, ∑ k ∈ Finset.range (F.card + 1),
        if weight F x = k then h (weight F x) *
          (pin (F ∪ T)ᶜ z f x * character T x) else 0 := Finset.sum_comm
    _ = raw (fun x => (∏ j ∈ K, ((weight F x : ℝ) - a j)) *
        pin (F ∪ T)ᶜ z f x) (F ∪ T) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single (weight F x)]
      · simp only [if_pos rfl, h, split]
        ring
      · intro b _ hb
        exact if_neg (Ne.symm hb)
      · intro hn
        exact (hn (hw x)).elim
    _ = 0 := root_high f z F (F ∪ T) Finset.subset_union_left a K
      (F ∪ T) (fun _ e => e) hd

/-- A nonzero face row must occupy at least `|F| + |T| + 1 - deg(f)`
distinct shells. This includes arbitrary pinned faces and arbitrary mixed pivots. -/
theorem face_shell_count (f : Cube ι → ℝ) (F T : Finset ι) (z : Cube ι)
    (hFT : Disjoint F T) (k : ℕ) (hk : k ≤ F.card) (hne : shell f F T z k ≠ 0) :
    (F ∪ T).card + 1 ≤ fourierDegree f +
      ((Finset.range (F.card + 1)).filter (fun b => shell f F T z b ≠ 0)).card := by
  classical
  let R := (Finset.range (F.card + 1)).filter (fun b => shell f F T z b ≠ 0)
  have hkr : k ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
  let K := R.erase k
  have hcard : K.card + 1 = R.card := Finset.card_erase_add_one hkr
  change (F ∪ T).card + 1 ≤ fourierDegree f + R.card
  by_contra! hlt
  have hd : fourierDegree f + K.card < (F ∪ T).card := by omega
  have hm := face_shell_moment f F T z hFT K (fun j => (j : ℝ)) hd
  rw [Finset.sum_eq_single k] at hm
  · have hp : (∏ j ∈ K, ((k : ℝ) - j)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      have hkj : k ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
      exact sub_ne_zero.mpr (by exact_mod_cast hkj)
    exact (mul_ne_zero (mul_ne_zero hp (pow_ne_zero _ (by norm_num))) hne) hm
  · intro b hb hbk
    by_cases hz : shell f F T z b = 0
    · rw [hz, mul_zero]
    · have hbK : b ∈ K := Finset.mem_erase.mpr ⟨hbk, Finset.mem_filter.mpr ⟨hb, hz⟩⟩
      have hp : (∏ j ∈ K, ((b : ℝ) - j)) = 0 := Finset.prod_eq_zero hbK (sub_self _)
      rw [hp, zero_mul, zero_mul]
  · intro hn
    exact (hn (Finset.mem_range.mpr (by omega))).elim

end FaceSpectrum
```
