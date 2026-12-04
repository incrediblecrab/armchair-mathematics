```lean
namespace AntichainDegree

variable {ι : Type*} [Fintype ι]

private def bits (x : Cube ι) : Finset ι :=
  Finset.univ.filter (fun i => x i = true)

private theorem mem_bits {x : Cube ι} {i : ι} :
    i ∈ bits x ↔ x i = true := by
  simp [bits]

private def HighZero (g : Cube ι → ℝ) (k : ℕ) : Prop :=
  ∀ s : Finset ι, k < s.card → fourierCoeff g s = 0

private theorem highDegree (g : Cube ι → ℝ) : HighZero g (fourierDegree g) := by
  classical
  intro s hs
  by_contra hn
  have h : s.card ≤ fourierDegree g := by
    unfold fourierDegree
    apply Finset.le_sup
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
  omega

private theorem highDot {g : Cube ι → ℝ} {k : ℕ} (hg : HighZero g k)
    (s : Finset ι) (hs : k < s.card) :
    (show ℝ from by classical exact ∑ x : Cube ι, g x * character s x) = 0 := by
  classical
  have h := hg s hs
  change (Fintype.card (Cube ι) : ℝ)⁻¹ * _ = 0 at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

private def Aff (h : Cube ι → ℝ) : Prop :=
  ∃ a : ℝ, ∃ w : ι → ℝ, ∀ x, h x = a + ∑ i, w i * sign (x i)

private theorem highStep {g h : Cube ι → ℝ} {k : ℕ}
    (hg : HighZero g k) (hh : Aff h) :
    HighZero (fun x => g x * h x) (k + 1) := by
  classical
  obtain ⟨a, w, hw⟩ := hh
  intro s hs
  let t (i : ι) := if i ∈ s then s.erase i else insert i s
  have large (i : ι) : k < (t i).card := by
    by_cases hi : i ∈ s
    · simp only [t, if_pos hi, Finset.card_erase_of_mem hi]
      omega
    · simp [t, hi] <;> omega
  have toggle (i : ι) (x : Cube ι) :
      character (t i) x = sign (x i) * character s x := by
    by_cases hi : i ∈ s
    · have he : character s x = sign (x i) * character (s.erase i) x := by
        calc
          character s x = character (insert i (s.erase i)) x := by
            rw [Finset.insert_erase hi]
          _ = _ := by
            unfold character
            rw [Finset.prod_insert (show i ∉ s.erase i by simp)]
      simp only [t, if_pos hi]
      rw [he]
      cases hx : x i <;> simp [sign]
    · simp [t, hi, character]
  have pt (x : Cube ι) :
      (g x * h x) * character s x =
        a * (g x * character s x) + ∑ i, w i * (g x * character (t i) x) := by
    rw [hw x]
    simp only [toggle, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro i _
      ring
  have hz : (∑ x : Cube ι, ∑ i, w i * (g x * character (t i) x)) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, fun i => highDot hg (t i) (large i), mul_zero,
      Finset.sum_const_zero]
  have h₀ := highDot hg s (by omega)
  change (Fintype.card (Cube ι) : ℝ)⁻¹ * (∑ x, (g x * h x) * character s x) = 0
  simp only [pt, Finset.sum_add_distrib, hz, add_zero, ← Finset.mul_sum, h₀, mul_zero]

private theorem highProd {α : Type*} {g : Cube ι → ℝ} {k : ℕ}
    (hg : HighZero g k) (u : Finset α) (h : α → Cube ι → ℝ)
    (hh : ∀ j ∈ u, Aff (h j)) :
    HighZero (fun x => g x * ∏ j ∈ u, h j x) (k + u.card) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using hg
  | @insert j u hj ih =>
    have h₁ := ih (fun i hi => hh i (Finset.mem_insert_of_mem hi))
    have h₂ := highStep h₁ (hh j (Finset.mem_insert_self _ _))
    simpa [hj, Nat.add_assoc, mul_assoc, mul_comm, mul_left_comm] using h₂

private theorem parity (x : Cube ι) :
    character Finset.univ x = (-1 : ℝ) ^ (bits x).card := by
  classical
  have h : (∏ i ∈ bits x, sign (x i)) = ∏ i, sign (x i) := by
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    cases hx : x i with
    | false => simp [sign]
    | true => exact (hi (mem_bits.mpr hx)).elim
  change (∏ i, sign (x i)) = _
  rw [← h]
  calc
    _ = ∏ _i ∈ bits x, (-1 : ℝ) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [sign, mem_bits.mp hi]
    _ = _ := by simp

private theorem pinAff (x : Cube ι) (i : ι) :
    Aff (fun y : Cube ι => if y i = x i then (1 : ℝ) else 0) := by
  classical
  refine ⟨1/2, fun j => if j = i then sign (x i)/2 else 0, ?_⟩
  intro y
  change (if y i = x i then (1 : ℝ) else 0) = 1/2 +
    ∑ j : ι, (if j = i then sign (x i)/2 else 0) * sign (y j)
  rw [Finset.sum_eq_single i]
  · cases hx : x i <;> cases hy : y i <;> norm_num [sign, hx, hy]
  · intro j _ hji
    simp [hji]
  · simp

private theorem isolatingCost {g : Cube ι → ℝ} {k : ℕ} (hg : HighZero g k)
    (x : Cube ι) (hx : g x ≠ 0) (u : Finset ι)
    (isol : ∀ y, g y ≠ 0 → (∀ i ∈ u, y i = x i) → y = x) :
    Fintype.card ι ≤ k + u.card := by
  classical
  by_contra! bad
  let h (i : ι) (y : Cube ι) : ℝ := if y i = x i then 1 else 0
  have hd := highProd hg u h (fun i _ => pinAff x i)
  have hz := highDot hd Finset.univ (by simpa using bad)
  change (∑ y : Cube ι, (g y * ∏ i ∈ u, h i y) * character Finset.univ y) = 0 at hz
  rw [Finset.sum_eq_single x] at hz
  · have eq : g x * (-1 : ℝ) ^ (bits x).card = 0 := by
      simpa [h, parity] using hz
    exact (mul_ne_zero hx (pow_ne_zero _ (by norm_num))) eq
  · intro y _ hne
    by_cases hy : g y = 0
    · simp [hy]
    · obtain ⟨i, hi, hdiff⟩ : ∃ i ∈ u, y i ≠ x i := by
        by_contra! he
        exact hne (isol y hy he)
      have hp : (∏ j ∈ u, h j y) = 0 :=
        Finset.prod_eq_zero hi (by simp [h, hdiff])
      simp [hp]
  · simp

private theorem layerAff (j : ℕ) :
    Aff (fun x : Cube ι => ((bits x).card : ℝ) - (j : ℝ)) := by
  classical
  refine ⟨(Fintype.card ι : ℝ)/2 - j, fun _ => -(1/2), ?_⟩
  intro x
  have cnt : ((bits x).card : ℝ) = ∑ i, if x i = true then (1 : ℝ) else 0 := by
    calc
      _ = ∑ _i ∈ bits x, (1 : ℝ) := by simp
      _ = _ := by unfold bits; rw [Finset.sum_filter]
  have bit (i : ι) : (if x i = true then (1 : ℝ) else 0) =
      1/2 + -(1/2) * sign (x i) := by
    cases hx : x i <;> norm_num [sign, hx]
  change ((bits x).card : ℝ) - (j : ℝ) = _
  rw [cnt]
  simp only [bit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem two_mul_card_le_three_mul_degree_of_antichain
    (g : Cube ι → ℝ) (nonneg : ∀ x, 0 ≤ g x) (nonzero : ∃ x, g x ≠ 0)
    (anti : ∀ x y, g x ≠ 0 → g y ≠ 0 →
      (∀ i, x i = true → y i = true) → x = y) :
    2 * Fintype.card ι ≤ 3 * fourierDegree g := by
  classical
  let m := Fintype.card ι
  let k := fourierDegree g
  have hg : HighZero g k := highDegree g
  have layers (x : Cube ι) (hx : g x ≠ 0) :
      (bits x).card ∈ Finset.Icc (m-k) k := by
    have h₁ := isolatingCost hg x hx (bits x) (by
      intro y hy he
      apply Eq.symm
      apply anti x y hx hy
      intro i hi
      exact (he i (mem_bits.mpr hi)).trans hi)
    have h₂ := isolatingCost hg x hx (Finset.univ \ bits x) (by
      intro y hy he
      apply anti y x hy hx
      intro i hi
      by_contra hn
      have hnot : i ∉ bits x := fun hh => hn (mem_bits.mp hh)
      have eq := he i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
      exact hn (eq.symm.trans hi))
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at h₂
    have hb : (bits x).card ≤ Fintype.card ι := Finset.card_le_univ _
    apply Finset.mem_Icc.mpr
    dsimp only [m]
    omega
  obtain ⟨x, hx⟩ := nonzero
  by_contra! bad
  change 3*k < 2*m at bad
  let u := (Finset.Icc (m-k) k).erase (bits x).card
  have hu : u.card = (k + 1 - (m-k)) - 1 := by
    simp only [u, Finset.card_erase_of_mem (layers x hx), Nat.card_Icc]
  have lx := (Finset.mem_Icc.mp (layers x hx)).1
  have ux := (Finset.mem_Icc.mp (layers x hx)).2
  have small : k + u.card < m := by omega
  let h (j : ℕ) (y : Cube ι) : ℝ := ((bits y).card : ℝ) - (j : ℝ)
  have hd := highProd hg u h (fun j _ => layerAff j)
  have hz := highDot hd Finset.univ (by simpa [m] using small)
  let c : ℝ := ∏ j ∈ u, h j x
  have hc : c ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hj' : j ≠ (bits x).card := (Finset.mem_erase.mp hj).1
    change ((bits x).card : ℝ) - (j : ℝ) ≠ 0
    apply sub_ne_zero.mpr
    exact_mod_cast hj'.symm
  have term (y : Cube ι) :
      (g y * ∏ j ∈ u, h j y) * character Finset.univ y =
        (if (bits y).card = (bits x).card then g y else 0) *
          (c * (-1 : ℝ)^(bits x).card) := by
    by_cases he : (bits y).card = (bits x).card
    · simp [he, h, c, parity, mul_assoc]
    · by_cases hy : g y = 0
      · simp [hy, he]
      · have hj : (bits y).card ∈ u := Finset.mem_erase.mpr ⟨he, layers y hy⟩
        have hp : (∏ j ∈ u, h j y) = 0 := Finset.prod_eq_zero hj (sub_self _)
        simp [he, hp]
  change (∑ y : Cube ι, (g y * ∏ j ∈ u, h j y) * character Finset.univ y) = 0 at hz
  simp only [term, ← Finset.sum_mul] at hz
  have pos : 0 < ∑ y : Cube ι, if (bits y).card = (bits x).card then g y else 0 := by
    apply Finset.sum_pos'
    · intro y _
      split_ifs <;> first | exact nonneg y | exact le_rfl
    · exact ⟨x, Finset.mem_univ _, by simpa using lt_of_le_of_ne (nonneg x) hx.symm⟩
  exact (mul_ne_zero pos.ne' (mul_ne_zero hc (pow_ne_zero _ (by norm_num)))) hz

def face (b : Bool) (x : Cube ι) : Cube (Option ι)
  | none => b
  | some i => x i

private theorem sum_indep {α : Type*} (I J : Fintype α) (F : α → ℝ) :
    (∑ x ∈ @Finset.univ α I, F x) = ∑ x ∈ @Finset.univ α J, F x := by
  rw [Subsingleton.elim I J]

private theorem sumFaces (F : Cube (Option ι) → ℝ) :
    (show ℝ from by classical exact ∑ y, F y) =
    (show ℝ from by classical exact
      (∑ x : Cube ι, F (face false x)) + ∑ x : Cube ι, F (face true x)) := by
  classical
  let e : Bool × Cube ι ≃ Cube (Option ι) :=
    { toFun := fun p => face p.1 p.2
      invFun := fun y => (y none, fun i => y (some i))
      left_inv := fun p => by cases p; rfl
      right_inv := fun y => by funext i; cases i <;> rfl }
  calc
    _ = ∑ p : Bool × Cube ι, F (e p) := (e.sum_comp F).symm
    _ = _ := by simp [Fintype.sum_prod_type, e, add_comm]

noncomputable def pivot (f : Cube (Option ι) → ℝ) (x : Cube ι) : ℝ :=
  f (face false x) - f (face true x)

private theorem pivot_zero (f : Cube (Option ι) → ℝ) (s : Finset ι)
    (hs : fourierDegree f < s.card + 1) : fourierCoeff (pivot f) s = 0 := by
  classical
  let e : ι ↪ Option ι := ⟨some, fun _ _ he => Option.some.inj he⟩
  let t := insert none (s.map e)
  have hn : none ∉ s.map e := by simp [e]
  have ht : t.card = s.card + 1 := by simp [t, hn]
  have ch (b : Bool) (x : Cube ι) :
      character t (face b x) = sign b * character s x := by
    change (∏ j ∈ insert none (s.map e), sign (face b x j)) =
      sign b * ∏ j ∈ s, sign (x j)
    rw [Finset.prod_insert hn, Finset.prod_map] <;> rfl
  have hz := highDot (highDegree f) t (ht ▸ hs)
  have H :
      (∑ x : Cube ι, f (face false x) * character t (face false x)) +
      (∑ x : Cube ι, f (face true x) * character t (face true x)) = 0 :=
    (sumFaces (fun y => f y * character t y)).symm.trans
      ((sum_indep _ _ (fun y => f y * character t y)).trans hz)
  have hsum : (∑ x : Cube ι, pivot f x * character s x) = 0 := by
    simp only [pivot, sub_mul, Finset.sum_sub_distrib]
    simpa [ch, sign, sub_eq_add_neg] using H
  change (Fintype.card (Cube ι) : ℝ)⁻¹ * (∑ x, pivot f x * character s x) = 0
  rw [hsum, mul_zero]

theorem dimension_of_antichain_pivot (f : Cube (Option ι) → ℝ)
    (nonneg : ∀ x, 0 ≤ pivot f x) (nonzero : ∃ x, pivot f x ≠ 0)
    (anti : ∀ x y, pivot f x ≠ 0 → pivot f y ≠ 0 →
      (∀ i, x i = true → y i = true) → x = y) :
    2 * Fintype.card (Option ι) + 1 ≤ 3 * fourierDegree f := by
  classical
  have base := two_mul_card_le_three_mul_degree_of_antichain
    (pivot f) nonneg nonzero anti
  have hle : fourierDegree (pivot f) ≤ fourierDegree f - 1 := by
    unfold fourierDegree at ⊢
    apply Finset.sup_le
    intro s hs
    have hn := (Finset.mem_filter.mp hs).2
    have hl : s.card + 1 ≤ fourierDegree f := by
      by_contra! h
      exact hn (pivot_zero f s h)
    change s.card ≤ fourierDegree f - 1
    omega
  obtain ⟨x, hx⟩ := nonzero
  have hp : 0 < ∑ y : Cube ι, pivot f y :=
    Finset.sum_pos' (fun y _ => nonneg y)
      ⟨x, Finset.mem_univ _, lt_of_le_of_ne (nonneg x) hx.symm⟩
  have hn : fourierCoeff (pivot f) ∅ ≠ 0 := by
    have hc : 0 < (Fintype.card (Cube ι) : ℝ)⁻¹ := by positivity
    simpa [fourierCoeff, average, character] using (mul_pos hc hp).ne'
  have hd : 0 < fourierDegree f := by
    by_contra! h
    exact hn (pivot_zero f ∅ (by simp; omega))
  rw [Fintype.card_option]
  omega

private theorem av_indep {α : Type*} (I J : Fintype α) (F : α → ℝ) :
    @average α I F = @average α J F := by
  rw [Subsingleton.elim I J]

private theorem av_le {α : Type*} [Fintype α] {f g : α → ℝ}
    (h : ∀ x, f x ≤ g x) : average f ≤ average g := by
  unfold average
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x) (by positivity)

private theorem av_const {α : Type*} [Fintype α] [Nonempty α] (v : ℝ) :
    average (fun _ : α => v) = v := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by positivity
  simp [average, ← mul_assoc, hc]

private theorem av_scale {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    average (fun x => c * f x) = c * average f := by
  unfold average
  rw [← Finset.mul_sum]
  ring

private theorem av_sum {α β : Type*} [Fintype α] (s : Finset β) (g : β → α → ℝ) :
    average (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, average (g i) := by
  unfold average
  rw [Finset.sum_comm, Finset.mul_sum]

private noncomputable def walk (s : Finset ι) (x : Cube ι) : ℝ :=
  ∑ i ∈ s, sign (x i)

variable [DecidableEq ι]

private noncomputable def mass (s : Finset ι) : ℝ :=
  average fun x : Cube ι => |walk s x|

private theorem mass_nonneg (s : Finset ι) : 0 ≤ mass s := by
  unfold mass average
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

private theorem mass_le_card (s : Finset ι) : mass s ≤ (s.card : ℝ) := by
  have ha (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]
  calc
    mass s ≤ average (fun _ : Cube ι => (s.card : ℝ)) := by
      apply av_le
      intro x
      calc
        |walk s x| ≤ ∑ i ∈ s, |sign (x i)| := Finset.abs_sum_le_sum_abs _ _
        _ = _ := by simp [ha]
    _ = _ := av_const _

private theorem away (s : Finset ι) (ho : s.card % 2 = 1) (x : Cube ι) :
    walk s x ≤ -1 ∨ 1 ≤ walk s x := by
  let v := (s.filter (fun i => x i = true)).card
  have cnt : (v : ℝ) = ∑ i ∈ s, if x i = true then (1 : ℝ) else 0 := by
    calc
      _ = ∑ _i ∈ s.filter (fun i => x i = true), (1 : ℝ) := by simp [v]
      _ = _ := by rw [Finset.sum_filter]
  have pt (i : ι) : sign (x i) = 1 - 2 * (if x i = true then (1 : ℝ) else 0) := by
    cases hx : x i <;> norm_num [sign, hx]
  have form : walk s x = (s.card : ℝ) - 2 * v := by
    simp only [walk, pt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← cnt,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [form]
  rcases (show s.card + 1 ≤ 2*v ∨ 2*v + 1 ≤ s.card by omega) with h | h
  · have h' : (s.card : ℝ) + 1 ≤ 2*(v : ℝ) := by exact_mod_cast h
    exact Or.inl (by linarith)
  · have h' : 2*(v : ℝ) + 1 ≤ (s.card : ℝ) := by exact_mod_cast h
    exact Or.inr (by linarith)

private theorem mass_even (s : Finset ι) (i : ι) (hi : i ∈ s) (hs : s.card % 2 = 0) :
    mass s = mass (s.erase i) := by
  let flip (x : Cube ι) (j : ι) := if j = i then !(x j) else x j
  have inv (x : Cube ι) : flip (flip x) = x := by
    funext j
    by_cases hj : j = i <;> simp [flip, hj]
  let e : Cube ι ≃ Cube ι := ⟨flip, flip, inv, inv⟩
  have ho : (s.erase i).card % 2 = 1 := by
    have hp := Finset.card_pos.mpr ⟨i, hi⟩
    rw [Finset.card_erase_of_mem hi]
    omega
  have stay (x : Cube ι) : walk (s.erase i) (flip x) = walk (s.erase i) x := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [flip, (Finset.mem_erase.mp hj).1]
  have decomp (x : Cube ι) : walk s x = walk (s.erase i) x + sign (x i) :=
    (Finset.sum_erase_add s (fun j => sign (x j)) hi).symm
  have pair (x : Cube ι) :
      |walk s x| + |walk s (flip x)| = 2 * |walk (s.erase i) x| := by
    let a := walk (s.erase i) x
    let b := sign (x i)
    have neg : sign (flip x i) = -b := by
      cases hx : x i <;> simp [flip, b, sign, hx]
    have hb : b = -1 ∨ b = 1 := by cases hx : x i <;> simp [b, sign, hx]
    rw [decomp x, decomp (flip x), stay, neg]
    change |a+b| + |a+ -b| = 2*|a|
    rcases away (s.erase i) ho x with ha | ha
    · change a ≤ -1 at ha
      have h₁ : a+b ≤ 0 := by rcases hb with h | h <;> linarith
      have h₂ : a+ -b ≤ 0 := by rcases hb with h | h <;> linarith
      rw [abs_of_nonpos h₁, abs_of_nonpos h₂, abs_of_nonpos (by linarith : a ≤ 0)]
      ring
    · change 1 ≤ a at ha
      have h₁ : 0 ≤ a+b := by rcases hb with h | h <;> linarith
      have h₂ : 0 ≤ a+ -b := by rcases hb with h | h <;> linarith
      rw [abs_of_nonneg h₁, abs_of_nonneg h₂, abs_of_nonneg (by linarith : 0 ≤ a)]
      ring
  have perm : (∑ x : Cube ι, |walk s (flip x)|) = ∑ x : Cube ι, |walk s x| :=
    e.sum_comp (fun x => |walk s x|)
  have hh := calc
    (∑ x : Cube ι, |walk s x|) + (∑ x : Cube ι, |walk s x|) =
        ∑ x : Cube ι, (|walk s x| + |walk s (flip x)|) := by
          rw [Finset.sum_add_distrib, perm]
    _ = 2 * ∑ x : Cube ι, |walk (s.erase i) x| := by simp only [pair, Finset.mul_sum]
  unfold mass average
  congr 1
  linarith only [hh]

private theorem leave (s : Finset ι) (j : ι) (hj : j ∈ s)
    (hmax : ∀ i ∈ s, mass (s.erase i) ≤ mass (s.erase j)) :
    ((s.card : ℝ)-1) * mass s ≤ (s.card : ℝ) * mass (s.erase j) := by
  have hp : 1 ≤ s.card := Finset.card_pos.mpr ⟨j,hj⟩
  have hn : 0 ≤ (s.card : ℝ)-1 := by
    have h : (1 : ℝ) ≤ s.card := by exact_mod_cast hp
    linarith
  have pt (x : Cube ι) :
      ((s.card : ℝ)-1)*|walk s x| ≤ ∑ i ∈ s, |walk (s.erase i) x| := by
    have term (i : ι) (hi : i ∈ s) : walk (s.erase i) x = walk s x - sign (x i) := by
      have h : walk (s.erase i) x + sign (x i) = walk s x :=
        Finset.sum_erase_add _ _ hi
      linarith
    have eq : (∑ i ∈ s, walk (s.erase i) x) = ((s.card : ℝ)-1)*walk s x := by
      rw [Finset.sum_congr rfl term, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      change (s.card : ℝ)*walk s x - walk s x = _
      ring
    rw [← abs_of_nonneg hn, ← abs_mul, ← eq]
    exact Finset.abs_sum_le_sum_abs _ _
  calc
    _ = average (fun x => ((s.card : ℝ)-1)*|walk s x|) := (av_scale _ _).symm
    _ ≤ average (fun x => ∑ i ∈ s, |walk (s.erase i) x|) := av_le pt
    _ = ∑ i ∈ s, mass (s.erase i) := av_sum s (fun i x => |walk (s.erase i) x|)
    _ ≤ ∑ _i ∈ s, mass (s.erase j) := Finset.sum_le_sum hmax
    _ = _ := by simp

private theorem walk_bounds (n : ℕ) : ∀ s : Finset ι, s.card = n →
    3*(mass s)^2 ≤ 2*(n : ℝ)+1 ∧
    (n % 2 = 0 → n ≠ 0 → 3*(mass s)^2 ≤ 2*(n : ℝ)-1) := by
  induction n with
  | zero =>
    intro s hs
    have he := Finset.card_eq_zero.mp hs
    subst s
    simp [mass, walk, average]
  | succ n ih =>
    intro s hs
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s (fun i => mass (s.erase i)) hne
    obtain ⟨old, even⟩ := ih (s.erase i) (by rw [Finset.card_erase_of_mem hi, hs]; omega)
    by_cases hn : n = 0
    · subst n
      have hu := mass_le_card s
      rw [hs] at hu
      norm_num at hu
      have hm := mass_nonneg s
      have sq : (mass s)^2 ≤ 1 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hu)
          (add_nonneg (by norm_num : (0 : ℝ) ≤ 1) hm)]
      constructor
      · calc
          3 * (mass s)^2 ≤ 3 * (1 : ℝ) := by linarith only [sq]
          _ = _ := by norm_num
      · norm_num
    by_cases hev : (n+1) % 2 = 0
    · have eq := mass_even s i hi (by omega)
      simp only [eq, Nat.cast_succ]
      exact ⟨by linarith only [old], fun _ _ => by linarith only [old]⟩
    · have prev := even (by omega) hn
      have hlinear := leave s i hi hmax
      rw [hs, Nat.cast_succ] at hlinear
      have lin : (n : ℝ)*mass s ≤ ((n : ℝ)+1)*mass (s.erase i) := by
        linarith only [hlinear]
      have hnr : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have sq : ((n : ℝ)*mass s)^2 ≤ (((n : ℝ)+1)*mass (s.erase i))^2 := by
        have pos : 0 ≤ ((n : ℝ)+1)*mass (s.erase i) + (n : ℝ)*mass s :=
          add_nonneg (mul_nonneg (by positivity) (mass_nonneg _))
            (mul_nonneg hnr.le (mass_nonneg _))
        nlinarith only [mul_nonneg (sub_nonneg.mpr lin) pos]
      refine ⟨?_, fun he => (hev he).elim⟩
      rw [Nat.cast_succ]
      by_contra! fail
      have bad := mul_pos (mul_pos hnr hnr) (sub_pos.mpr fail)
      nlinarith only [bad, sq, mul_nonneg (sq_nonneg ((n : ℝ)+1)) (sub_nonneg.mpr prev)]

theorem sharp_of_active_card (f : Cube ι → ℝ) (hf : IsBoolean f) (s : Finset ι)
    (hs : ∀ i, i ∉ s → fourierCoeff f {i} = 0)
    (hd : 2 * s.card + 1 ≤ 3 * fourierDegree f) :
    singletonSum f ≤ Real.sqrt (fourierDegree f) := by
  classical
  have eq : singletonSum f = average (fun x => f x * walk s x) := by
    calc
      singletonSum f = ∑ i ∈ s, fourierCoeff f {i} :=
        (Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => hs i hi)).symm
      _ = _ := by
        simp only [fourierCoeff, walk, character, Finset.prod_singleton,
          Finset.mul_sum, av_sum] <;>
          exact Finset.sum_congr rfl
            (fun i _ => av_indep _ _ (fun x : Cube ι => f x * sign (x i)))
  have h : singletonSum f ≤ mass s := by
    rw [eq]
    apply av_le
    intro x
    rcases hf x with hx | hx
    · rw [hx, neg_one_mul]
      exact neg_le_abs _
    · rw [hx, one_mul]
      exact le_abs_self _
  have bound := (walk_bounds (ι := ι) s.card s rfl).1
  have hr : 2*(s.card : ℝ)+1 ≤ 3*(fourierDegree f : ℝ) := by exact_mod_cast hd
  calc
    _ ≤ mass s := h
    _ ≤ |mass s| := le_abs_self _
    _ = Real.sqrt ((mass s)^2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by linarith only [hr, bound])

theorem sharp_of_dimension (f : Cube ι → ℝ) (hf : IsBoolean f)
    (hd : 2 * Fintype.card ι + 1 ≤ 3 * fourierDegree f) :
    singletonSum f ≤ Real.sqrt (fourierDegree f) := by
  apply sharp_of_active_card f hf Finset.univ
  · intro i hi
    exact (hi (Finset.mem_univ i)).elim
  · simpa only [Finset.card_univ] using hd

theorem sharp_of_antichain_pivot (f : Cube (Option ι) → ℝ) (hf : IsBoolean f)
    (nonneg : ∀ x, 0 ≤ pivot f x) (nonzero : ∃ x, pivot f x ≠ 0)
    (anti : ∀ x y, pivot f x ≠ 0 → pivot f y ≠ 0 →
      (∀ i, x i = true → y i = true) → x = y) :
    singletonSum f ≤ Real.sqrt (fourierDegree f) := by
  classical
  exact sharp_of_dimension f hf (dimension_of_antichain_pivot f nonneg nonzero anti)

private noncomputable def weight (w : ι → ℝ) (x : Cube ι) : ℝ :=
  ∑ i, if x i then w i else 0

noncomputable def cutoff (a q : ℝ) (w : ι → ℝ) (y : Cube (Option ι)) : ℝ :=
  if (if y none then a else 0) + weight w (fun i => y (some i)) < q then 1 else -1

theorem sharp_cutoff (a q : ℝ) (w : ι → ℝ) (ha : 0 < a) (hw : ∀ i, a ≤ w i)
    (relevant : ∃ x, pivot (cutoff a q w) x ≠ 0) :
    singletonSum (cutoff a q w) ≤ Real.sqrt (fourierDegree (cutoff a q w)) := by
  let wt : Cube ι → ℝ := weight w
  have rule (x : Cube ι) : pivot (cutoff a q w) x =
      (if wt x < q then (1 : ℝ) else -1) - (if a+wt x < q then 1 else -1) := by
    change (if (0 : ℝ) + wt x < q then (1 : ℝ) else -1) -
      (if a + wt x < q then 1 else -1) = _
    by_cases h : wt x < q <;> by_cases k : a + wt x < q <;> simp [h, k]
  have support (x : Cube ι) (hx : pivot (cutoff a q w) x ≠ 0) :
      wt x < q ∧ q ≤ a+wt x := by
    rw [rule] at hx
    by_cases h : wt x < q
    · refine ⟨h, ?_⟩
      by_contra! hh
      simp [h, hh] at hx
    · have hh : ¬ a+wt x < q := by linarith
      simp [h, hh] at hx
  apply sharp_of_antichain_pivot
  · intro x
    unfold cutoff
    split_ifs <;> simp
  · intro x
    rw [rule]
    split_ifs <;> norm_num <;> linarith
  · exact relevant
  · intro x y hx hy hsub
    by_contra hn
    obtain ⟨i, hdiff⟩ : ∃ i, x i ≠ y i := by
      by_contra! hall
      exact hn (funext hall)
    have xb : x i = false := by
      cases hi : x i with
      | false => rfl
      | true => exact (hdiff (hi.trans (hsub i hi).symm)).elim
    have yb : y i = true := by
      cases hi : y i with
      | false => exact (hdiff (xb.trans hi.symm)).elim
      | true => rfl
    let d (j : ι) : ℝ := (if y j then w j else 0) - (if x j then w j else 0)
    have pos (j : ι) : 0 ≤ d j := by
      cases hj : x j with
      | false =>
        cases hk : y j <;> simp [d, hj, hk] <;> linarith [hw j]
      | true => simp [d, hj, hsub j hj]
    have lb : d i ≤ ∑ j, d j :=
      Finset.single_le_sum (fun j _ => pos j) (Finset.mem_univ i)
    have eq : (∑ j, d j) = wt y - wt x := by
      simp [d, wt, weight, Finset.sum_sub_distrib]
    rw [eq, show d i = w i by simp [d, xb, yb]] at lb
    linarith only [lb, hw i, (support x hx).2, (support y hy).1]

end AntichainDegree
```
