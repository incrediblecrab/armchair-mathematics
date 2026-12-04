```lean
namespace FaceSpectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def weight (F : Finset ι) (x : Cube ι) : ℕ :=
  (F.filter (fun i => x i = true)).card

def pin (u : Finset ι) (z : Cube ι) (f : Cube ι → ℝ) (x : Cube ι) : ℝ :=
  if ∀ i ∈ u, x i = z i then f x else 0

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
      change ((c + ∑ i ∈ u, w i * sign (x i)) * g x) * character s x = _
      simp only [add_mul, Finset.sum_mul]
      apply congrArg₂ (· + ·)
      · ring
      · apply Finset.sum_congr rfl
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
  | empty =>
    have he : pin (∅ : Finset ι) z f = f := by funext x; simp [pin]
    rw [he]
    exact raw_high f s hd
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
    cases h : x i <;> norm_num [sign, h] at ih ⊢ <;> linarith only [ih]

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
      · simp [h, split] <;> ring
      · intro b _ hb
        exact if_neg (Ne.symm hb)
      · intro hn
        exact (hn (hw x)).elim
    _ = 0 := root_high f z F (F ∪ T) Finset.subset_union_left a K
      (F ∪ T) (fun _ e => e) hd

noncomputable def occupied (f : Cube ι → ℝ) (F T : Finset ι) (z : Cube ι) : ℕ :=
  ((Finset.range (F.card + 1)).filter (fun b => shell f F T z b ≠ 0)).card

theorem face_shell_count (f : Cube ι → ℝ) (F T : Finset ι) (z : Cube ι)
    (hFT : Disjoint F T) (k : ℕ) (hk : k ≤ F.card) (hne : shell f F T z k ≠ 0) :
    (F ∪ T).card + 1 ≤ fourierDegree f + occupied f F T z := by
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

def pattern (F B : Finset ι) (z : Cube ι) : Cube ι :=
  fun i => if i ∈ F then decide (i ∈ B) else z i

private theorem pin_pattern (f : Cube ι → ℝ) (F T B : Finset ι) (z : Cube ι)
    (hFT : Disjoint F T) (hB : B ⊆ F) (x : Cube ι) :
    pin Tᶜ (pattern F B z) f x =
      if F.filter (fun i => x i = true) = B then pin (F ∪ T)ᶜ z f x else 0 := by
  have hc : (∀ i ∈ Tᶜ, x i = pattern F B z i) ↔
      F.filter (fun i => x i = true) = B ∧ ∀ i ∈ (F ∪ T)ᶜ, x i = z i := by
    constructor
    · intro h
      constructor
      · ext i
        by_cases hi : i ∈ F
        · have ht := Finset.disjoint_left.mp hFT hi
          have he : x i = decide (i ∈ B) := by
            simpa [pattern, hi] using h i (Finset.mem_compl.mpr ht)
          simp [hi, he]
        · have hn : i ∉ B := fun q => hi (hB q)
          simp [hi, hn]
      · intro i hi
        have hn := Finset.mem_compl.mp hi
        have hf : i ∉ F := fun q => hn (Finset.mem_union.mpr (Or.inl q))
        have ht : i ∉ T := fun q => hn (Finset.mem_union.mpr (Or.inr q))
        simpa [pattern, hf] using h i (Finset.mem_compl.mpr ht)
    · rintro ⟨hb, hz⟩ i hi
      by_cases hf : i ∈ F
      · have hh : i ∈ F.filter (fun j => x j = true) ↔ i ∈ B := by rw [hb]
        have he : x i = true ↔ i ∈ B := by simpa [hf] using hh
        by_cases hm : i ∈ B
        · simp [pattern, hf, hm, he.mpr hm]
        · cases e : x i
          · simp [pattern, hf, hm]
          · exact (hm (he.mp e)).elim
      · have ht := Finset.mem_compl.mp hi
        have ho : i ∈ (F ∪ T)ᶜ := by simp [hf, ht]
        simpa [pattern, hf] using hz i ho
  by_cases e : F.filter (fun i => x i = true) = B
  · by_cases q : ∀ i ∈ (F ∪ T)ᶜ, x i = z i
    · have h := hc.mpr ⟨e, q⟩
      simp only [pin, if_pos h, if_pos e, if_pos q]
    · have h : ¬ ∀ i ∈ Tᶜ, x i = pattern F B z i := fun h => q (hc.mp h).2
      simp only [pin, if_neg h, if_pos e, if_neg q]
  · have h : ¬ ∀ i ∈ Tᶜ, x i = pattern F B z i := fun h => e (hc.mp h).1
    simp only [pin, if_neg h, if_neg e]

private theorem shell_cells (f : Cube ι → ℝ) (F T : Finset ι) (z : Cube ι)
    (hFT : Disjoint F T) (k : ℕ) :
    shell f F T z k = ∑ B ∈ F.powerset,
      if B.card = k then shell f ∅ T (pattern F B z) 0 else 0 := by
  have he (v : Cube ι) : shell f ∅ T v 0 =
      ∑ x : Cube ι, pin Tᶜ v f x * character T x := by simp [shell, weight]
  calc
    _ = ∑ x : Cube ι, ∑ B ∈ F.powerset,
        if B.card = k then pin Tᶜ (pattern F B z) f x * character T x else 0 := by
      unfold shell
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single (F.filter (fun i => x i = true))]
      · rw [pin_pattern f F T _ z hFT (Finset.filter_subset _ _) x]
        simp [weight]
      · intro B hb hne
        rw [pin_pattern f F T B z hFT (Finset.mem_powerset.mp hb) x, if_neg (Ne.symm hne)]
        simp
      · intro hn
        exact (hn (Finset.mem_powerset.mpr (Finset.filter_subset _ _))).elim
    _ = ∑ B ∈ F.powerset, ∑ x : Cube ι,
        if B.card = k then pin Tᶜ (pattern F B z) f x * character T x else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro B _
      by_cases e : B.card = k <;> simp [e, he]

private theorem pure_cell (f : Cube ι → ℝ) (F T C : Finset ι) (v : Cube ι)
    (hFT : Disjoint F T) (hC : C ⊆ F)
    (hu : ∀ B ⊆ F, B.card = C.card → B = C) (hv : pattern F C v = v) :
    shell f F T v C.card = shell f ∅ T v 0 := by
  rw [shell_cells f F T v hFT, Finset.sum_eq_single C]
  · simp [hv]
  · intro B hb hn
    exact if_neg (fun e => hn (hu B (Finset.mem_powerset.mp hb) e))
  · intro hn
    exact (hn (Finset.mem_powerset.mpr hC)).elim

private theorem live_cell (f : Cube ι → ℝ) (F T : Finset ι) (z : Cube ι)
    (hFT : Disjoint F T) (j : ℕ) (hj : shell f F T z j ≠ 0) :
    ∃ B, B ⊆ F ∧ B.card = j ∧ shell f ∅ T (pattern F B z) 0 ≠ 0 := by
  by_contra! h
  apply hj
  rw [shell_cells f F T z hFT]
  apply Finset.sum_eq_zero
  intro B hb
  by_cases e : B.card = j
  · simp [e, h B (Finset.mem_powerset.mp hb) e]
  · simp [e]

theorem comparable_shell_budget (f : Cube ι → ℝ) (F T : Finset ι) (z : Cube ι)
    (hFT : Disjoint F T) (k : ℕ) (hk : k ≤ F.card) (hne : shell f F T z k ≠ 0)
    (lo hi : ℕ)
    (cones : ∀ B ⊆ F, let v := pattern F B z
      shell f ∅ T v 0 ≠ 0 →
        occupied f B T v ≤ lo + 1 ∧ occupied f (F \ B) T v ≤ hi + 1) :
    2 * F.card + 3 * T.card ≤ 3 * fourierDegree f + lo + hi := by
  classical
  let R := (Finset.range (F.card + 1)).filter (fun b => shell f F T z b ≠ 0)
  have bounds (j : ℕ) (hj : j ∈ R) :
      j + T.card ≤ fourierDegree f + lo ∧
        F.card + T.card ≤ j + fourierDegree f + hi := by
    obtain ⟨B, hBF, hsize, hval⟩ :=
      live_cell f F T z hFT j (Finset.mem_filter.mp hj).2
    let v := pattern F B z
    let A := F \ B
    have hBT : Disjoint B T := Finset.disjoint_left.mpr fun i h hb =>
      Finset.disjoint_left.mp hFT (hBF h) hb
    have hAT : Disjoint A T := Finset.disjoint_left.mpr fun i h hb =>
      Finset.disjoint_left.mp hFT (Finset.mem_sdiff.mp h).1 hb
    have hvB : pattern B B v = v := by
      funext i
      by_cases h : i ∈ B
      · simp [pattern, v, h, hBF h]
      · simp [pattern, h]
    have hvA : pattern A ∅ v = v := by
      funext i
      by_cases h : i ∈ A
      · obtain ⟨hf, hb⟩ := Finset.mem_sdiff.mp h
        simp [pattern, v, hf, hb, h]
      · simp [pattern, h]
    have hL : shell f B T v B.card ≠ 0 := by
      rw [pure_cell f B T B v hBT (fun _ e => e)
        (fun _ hs he => Finset.eq_of_subset_of_card_le hs he.ge) hvB]
      exact hval
    have hU : shell f A T v 0 ≠ 0 := by
      have hu := pure_cell f A T ∅ v hAT (Finset.empty_subset _)
        (fun _ _ he => Finset.card_eq_zero.mp (by simpa using he)) hvA
      simpa only [Finset.card_empty] using hu.trans_ne hval
    have h₁ := face_shell_count f B T v hBT B.card (le_refl _) hL
    have h₂ := face_shell_count f A T v hAT 0 (Nat.zero_le _) hU
    rw [Finset.card_union_of_disjoint hBT] at h₁
    rw [Finset.card_union_of_disjoint hAT] at h₂
    obtain ⟨hl, hh⟩ := cones B hBF hval
    change occupied f B T v ≤ lo + 1 at hl
    change occupied f A T v ≤ hi + 1 at hh
    have hA : A.card = F.card - B.card := Finset.card_sdiff_of_subset hBF
    have hB := Finset.card_le_card hBF
    omega
  have sub : R ⊆ Finset.Icc (F.card + T.card - (fourierDegree f + hi))
      (fourierDegree f + lo - T.card) := by
    intro j hj
    obtain ⟨h₁, h₂⟩ := bounds j hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hc := Finset.card_le_card sub
  rw [Nat.card_Icc] at hc
  have hfull := face_shell_count f F T z hFT k hk hne
  change (F ∪ T).card + 1 ≤ fourierDegree f + R.card at hfull
  rw [Finset.card_union_of_disjoint hFT] at hfull
  have hkr : k ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
  obtain ⟨h₁, h₂⟩ := bounds k hkr
  omega

noncomputable def cell (f : Cube ι → ℝ) (F T : Finset ι) (z : Cube ι)
    (B : Finset ι) : ℝ := shell f ∅ T (pattern F B z) 0

private theorem down_pattern (F B J : Finset ι) (z : Cube ι)
    (hBF : B ⊆ F) (hJB : J ⊆ B) :
    pattern B J (pattern F B z) = pattern F J z := by
  funext i
  by_cases h : i ∈ B
  · simp [pattern, h, hBF h]
  · have hj : i ∉ J := fun hi => h (hJB hi)
    simp [pattern, h, hj]

/-- A rank labeling need only be strictly increasing on comparable live cells.
Thus it can be chosen to be longest-chain length minus one. No monotonicity or
sign coherence is required of the mixed derivative itself. -/
theorem live_rank_bound (f : Cube ι → ℝ) (F T : Finset ι) (z : Cube ι)
    (hFT : Disjoint F T) (r : Finset ι → ℕ)
    (hr : ∀ A B, A ⊆ B → A ≠ B → B ⊆ F →
      cell f F T z A ≠ 0 → cell f F T z B ≠ 0 → r A < r B)
    (B : Finset ι) (hBF : B ⊆ F) (hb : cell f F T z B ≠ 0) :
    B.card + 1 ≤ (r B + 1) * (fourierDegree f + 1 - T.card) := by
  classical
  let D := fourierDegree f + 1 - T.card
  have aux : ∀ n : ℕ, ∀ B ⊆ F, r B = n → cell f F T z B ≠ 0 →
      B.card + 1 ≤ (n + 1) * D := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro C hCF hn hC
      let v := pattern F C z
      have hCT : Disjoint C T := Finset.disjoint_left.mpr fun i h ht =>
        Finset.disjoint_left.mp hFT (hCF h) ht
      have hv : pattern C C v = v := down_pattern F C C z hCF (fun _ a => a)
      have top : shell f C T v C.card ≠ 0 := by
        rw [pure_cell f C T C v hCT (fun _ a => a)
          (fun _ hs he => Finset.eq_of_subset_of_card_le hs he.ge) hv]
        exact hC
      have ht := face_shell_count f C T v hCT C.card (le_refl _) top
      rw [Finset.card_union_of_disjoint hCT] at ht
      let S := (Finset.range (C.card+1)).filter (fun j => shell f C T v j ≠ 0)
      have hsub : S ⊆ insert C.card (Finset.range (n * D)) := by
        intro j hj
        by_cases he : j = C.card
        · exact he ▸ Finset.mem_insert_self _ _
        · obtain ⟨A,hAC,ha,hl⟩ := live_cell f C T v hCT j (Finset.mem_filter.mp hj).2
          have hA : cell f F T z A ≠ 0 := by
            unfold cell
            rwa [← down_pattern F C A z hCF hAC]
          have hne : A ≠ C := by rintro rfl; exact he ha.symm
          have hlt : r A < n := hn ▸ hr A C hAC hne hCF hA hC
          have hprev := ih (r A) hlt A (hAC.trans hCF) rfl hA
          have hmul := Nat.mul_le_mul_right D (Nat.succ_le_of_lt hlt)
          apply Finset.mem_insert_of_mem
          apply Finset.mem_range.mpr
          omega
      have hsize := (Finset.card_le_card hsub).trans
        (Finset.card_insert_le C.card (Finset.range (n * D)))
      rw [Finset.card_range] at hsize
      change C.card + T.card + 1 ≤ fourierDegree f + S.card at ht
      rw [Nat.add_mul, one_mul]
      dsimp only [D] at ht hsize ⊢
      omega
  exact aux (r B) B hBF rfl hb

/-- A pivot supported on a poset of height at most `h` gives a dimension
bound even when its support is not an antichain. For a full singleton pivot
this is `n + 1 ≤ (h+1)*degree`, whenever its mean is nonzero (more generally,
one nonzero radial shell suffices). -/
theorem pivot_height_budget (f : Cube ι → ℝ) (F T : Finset ι) (z : Cube ι)
    (hFT : Disjoint F T) (r : Finset ι → ℕ) (h : ℕ)
    (hr : ∀ A B, A ⊆ B → A ≠ B → B ⊆ F →
      cell f F T z A ≠ 0 → cell f F T z B ≠ 0 → r A < r B)
    (cap : ∀ B ⊆ F, cell f F T z B ≠ 0 → r B < h)
    (k : ℕ) (hk : k ≤ F.card) (hn : shell f F T z k ≠ 0) :
    F.card + T.card + 1 ≤ fourierDegree f + h * (fourierDegree f + 1 - T.card) := by
  classical
  let D := fourierDegree f + 1 - T.card
  let R := (Finset.range (F.card+1)).filter (fun j => shell f F T z j ≠ 0)
  have sub : R ⊆ Finset.range (h * D) := by
    intro j hj
    obtain ⟨B,hBF,hjB,hl⟩ := live_cell f F T z hFT j (Finset.mem_filter.mp hj).2
    have h₁ := live_rank_bound f F T z hFT r hr B hBF hl
    have h₂ := Nat.mul_le_mul_right D (Nat.succ_le_of_lt (cap B hBF hl))
    change B.card + 1 ≤ (r B + 1) * D at h₁
    exact Finset.mem_range.mpr (by omega)
  have hsize := Finset.card_le_card sub
  rw [Finset.card_range] at hsize
  have hfull := face_shell_count f F T z hFT k hk hn
  rw [Finset.card_union_of_disjoint hFT] at hfull
  exact hfull.trans (Nat.add_le_add_left hsize _)

end FaceSpectrum
```
