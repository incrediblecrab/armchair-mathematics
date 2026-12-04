```lean
namespace ChainHeight

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def marks (b : Bool) (x : Cube ι) : Finset ι :=
  Finset.univ.filter (fun i => x i = b)

private def wt (b : Bool) (F : Finset ι) (x : Cube ι) : ℕ :=
  (F.filter (fun i => x i = b)).card

private def pin (u : Finset ι) (v : Cube ι) (f : Cube ι → ℝ) (x : Cube ι) : ℝ :=
  if ∀ i ∈ u, x i = v i then f x else 0

private noncomputable def raw (f : Cube ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ x, f x * character S x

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

private theorem pin_high (f : Cube ι → ℝ) (v : Cube ι) (u s : Finset ι)
    (hus : Disjoint u s) (hd : fourierDegree f < s.card) :
    raw (pin u v f) s = 0 := by
  induction u using Finset.induction_on generalizing s with
  | empty =>
    have he : pin (∅ : Finset ι) v f = f := by funext x; simp [pin]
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
    have he : pin (insert j u) v f = fun x =>
        ((1 / 2 : ℝ) + ∑ i ∈ ({j} : Finset ι), (sign (v i) / 2) * sign (x i)) *
          pin u v f x := by
      funext x
      cases hx : x j <;> cases hv : v j <;>
        norm_num [pin, Finset.forall_mem_insert, hx, hv, sign]
    have h₀ := ih s hu hd
    have h₁ := ih (insert j s) hu'
      (hd.trans_le (Finset.card_le_card (Finset.subset_insert j s)))
    rw [he, raw_affine]
    simp [toggle, hjs, h₀, h₁]

private theorem wt_aff (b : Bool) (F : Finset ι) (a : ℝ) (x : Cube ι) :
    (wt b F x : ℝ) - a =
      (F.card : ℝ)/2 - a + ∑ i ∈ F, (sign b / 2) * sign (x i) := by
  have ht (i : ι) : (if x i = b then (1 : ℝ) else 0) =
      1/2 + (sign b / 2) * sign (x i) := by
    cases b <;> cases he : x i <;> norm_num [sign]
  have hw : (wt b F x : ℝ) = ∑ i ∈ F, if x i = b then (1 : ℝ) else 0 := by
    simp [wt, ← Finset.sum_filter]
  rw [hw]
  simp_rw [ht, Finset.sum_add_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

private theorem root_high (f : Cube ι → ℝ) (v : Cube ι) (b : Bool) (F : Finset ι)
    (K : Finset ℕ) (s : Finset ι) (hs : s ⊆ F)
    (hd : fourierDegree f + K.card < s.card) :
    raw (fun x => (∏ j ∈ K, ((wt b F x : ℝ) - j)) * pin Fᶜ v f x) s = 0 := by
  induction K using Finset.induction_on generalizing s with
  | empty =>
    have hdis : Disjoint Fᶜ s := Finset.disjoint_left.mpr fun i hi his =>
      (Finset.mem_compl.mp hi) (hs his)
    simpa only [Finset.prod_empty, one_mul] using
      pin_high f v Fᶜ s hdis (by simpa using hd)
  | @insert j K hj ih =>
    rw [Finset.card_insert_of_notMem hj] at hd
    let g (x : Cube ι) := (∏ t ∈ K, ((wt b F x : ℝ) - t)) * pin Fᶜ v f x
    have he : (fun x : Cube ι =>
        (∏ t ∈ insert j K, ((wt b F x : ℝ) - t)) * pin Fᶜ v f x) =
        fun x => (((F.card : ℝ)/2 - j) +
          ∑ i ∈ F, (sign b/2) * sign (x i)) * g x := by
      funext x
      rw [Finset.prod_insert hj, ← wt_aff b F (j : ℝ) x]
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
        · intro t ht
          rcases Finset.mem_insert.mp ht with e | e
          · exact e ▸ hi
          · exact hs e
        · rw [Finset.card_insert_of_notMem q]
          omega
    rw [hz, mul_zero]

private theorem mem_marks (b : Bool) (x : Cube ι) (i : ι) :
    i ∈ marks b x ↔ x i = b := by simp [marks]

private theorem marks_inj (b : Bool) : Function.Injective (marks (ι := ι) b) := by
  intro x y he
  funext i
  have h : x i = b ↔ y i = b := by
    rw [← mem_marks b x i, ← mem_marks b y i, he]
  cases b <;> cases hx : x i <;> cases hy : y i <;> simp_all

private theorem marks_compl (b : Bool) (x : Cube ι) :
    marks (!b) x = (marks b x)ᶜ := by
  ext i
  cases b <;> cases h : x i <;> simp [marks, h]

private theorem wt_of_sub (b : Bool) (F : Finset ι) (x : Cube ι)
    (hs : marks b x ⊆ F) : wt b F x = (marks b x).card := by
  unfold wt
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]
  rw [← mem_marks b x i]
  exact ⟨And.right, fun h => ⟨hs h, h⟩⟩

/-- A set of weights covering all proper live predecessors of a live vertex
pays for the part of its weight exceeding the degree. -/
theorem cone_cost (f : Cube ι → ℝ) (b : Bool) (v : Cube ι) (hv : f v ≠ 0)
    (S : Finset ℕ)
    (cover : ∀ x, f x ≠ 0 → marks b x ⊆ marks b v → x ≠ v → (marks b x).card ∈ S) :
    (marks b v).card ≤ fourierDegree f + S.card := by
  classical
  let F := marks b v
  let K := S.erase F.card
  have hK : K.card ≤ S.card := Finset.card_le_card (Finset.erase_subset _ _)
  have wv : wt b F v = F.card := wt_of_sub b F v (fun _ h => h)
  by_contra! h
  have hz := root_high f v b F K F (fun _ e => e) (by change fourierDegree f + K.card < F.card; omega)
  unfold raw at hz
  rw [Finset.sum_eq_single v] at hz
  · have hp : (∏ j ∈ K, ((wt b F v : ℝ) - j)) ≠ 0 := by
      rw [wv]
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      apply sub_ne_zero.mpr
      exact_mod_cast Ne.symm (Finset.mem_erase.mp hj).1
    have hc : character F v ≠ 0 := by
      intro q
      simpa [q] using cut_char_self F v
    have hpin : pin Fᶜ v f v = f v := by simp [pin]
    exact (mul_ne_zero (mul_ne_zero hp (hpin.trans_ne hv)) hc) hz
  · intro x _ hne
    by_cases q : ∀ i ∈ Fᶜ, x i = v i
    · by_cases hf : f x = 0
      · simp [pin, q, hf]
      have hsub : marks b x ⊆ F := by
        intro i hi
        by_contra hn
        have hx := (mem_marks b x i).mp hi
        exact hn ((mem_marks b v i).mpr ((q i (Finset.mem_compl.mpr hn)).symm.trans hx))
      have hlt : (marks b x).card ≠ F.card := by
        intro he
        exact hne (marks_inj b (Finset.eq_of_subset_of_card_le hsub he.ge))
      have hm : (marks b x).card ∈ K := Finset.mem_erase.mpr ⟨hlt, cover x hf hsub hne⟩
      have hp : (∏ j ∈ K, ((wt b F x : ℝ) - j)) = 0 :=
        Finset.prod_eq_zero hm (by rw [wt_of_sub b F x hsub, sub_self])
      simp only [hp, zero_mul]
    · simp [pin, q]
  · simp

private theorem rank_envelope (f : Cube ι → ℝ) (b : Bool) (r : Cube ι → ℕ)
    (hr : ∀ x y, f x ≠ 0 → f y ≠ 0 → marks b x ⊆ marks b y → x ≠ y → r x < r y)
    (a : ℕ) (floor : ∀ x, f x ≠ 0 → a ≤ (marks b x).card) (v : Cube ι) (hv : f v ≠ 0) :
    (marks b v).card + 1 ≤ a + (r v + 1) * (fourierDegree f + 1 - a) := by
  let D := fourierDegree f + 1 - a
  have aux : ∀ n : ℕ, ∀ y, r y = n → f y ≠ 0 →
      (marks b y).card + 1 ≤ a + (n + 1) * D := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro y hy hl
      let S := Finset.Ico a (a + n*D)
      have hs : S.card = n*D := by simp [S, Nat.card_Ico]
      have hh := cone_cost f b y hl S (by
        intro x hx hsub hne
        have hlt : r x < n := hy ▸ hr x y hx hl hsub hne
        have hprev := ih (r x) hlt x rfl hx
        have hmul := Nat.mul_le_mul_right D (show r x + 1 ≤ n by omega)
        exact Finset.mem_Ico.mpr ⟨floor x hx, by omega⟩)
      rw [hs] at hh
      rw [Nat.add_mul, one_mul]
      have hd : fourierDegree f + 1 ≤ a + D := by dsimp [D]; omega
      omega
  exact aux (r v) v rfl hv

/-- For height at least two the full dimension bound needs only a nonzero
value, not a nonzero mean or even a nonzero radial shell. -/
theorem support_height (f : Cube ι → ℝ) (nonzero : ∃ x, f x ≠ 0)
    (h : ℕ) (hh : 2 ≤ h) (r : Cube ι → ℕ)
    (cap : ∀ x, f x ≠ 0 → r x < h)
    (inc : ∀ x y, f x ≠ 0 → f y ≠ 0 → marks true x ⊆ marks true y →
      x ≠ y → r x < r y) :
    Fintype.card ι + 1 ≤ h * (fourierDegree f + 1) := by
  classical
  have hex : ∃ a : ℕ, ∃ b : Bool, ∃ x : Cube ι, f x ≠ 0 ∧ (marks b x).card = a := by
    obtain ⟨x,hx⟩ := nonzero
    exact ⟨_, true, x, hx, rfl⟩
  let a := Nat.find hex
  obtain ⟨b,v,hv,he⟩ := Nat.find_spec hex
  change (marks b v).card = a at he
  have floor (c : Bool) (x : Cube ι) (hx : f x ≠ 0) : a ≤ (marks c x).card :=
    Nat.find_min' hex ⟨c,x,hx,rfl⟩
  let rank (c : Bool) (x : Cube ι) := if c then r x else h-1-r x
  have rc (c : Bool) (x : Cube ι) (hx : f x ≠ 0) : rank c x < h := by
    cases c <;> simp [rank] <;> have := cap x hx <;> omega
  have ri (c : Bool) (x y : Cube ι) (hx : f x ≠ 0) (hy : f y ≠ 0)
      (hs : marks c x ⊆ marks c y) (hne : x ≠ y) : rank c x < rank c y := by
    cases c
    · have hrev : marks true y ⊆ marks true x := by
        intro i hi
        by_contra hn
        have hx' : x i ≠ true := fun q => hn ((mem_marks true x i).mpr q)
        have hxf : x i = false := by cases e : x i <;> simp_all
        have hy' := (mem_marks false y i).mp (hs ((mem_marks false x i).mpr hxf))
        have := (mem_marks true y i).mp hi
        simp_all
      have := inc y x hy hx hrev (Ne.symm hne)
      have := cap x hx
      simp only [rank, Bool.false_eq_true, ↓reduceIte]
      omega
    · exact inc x y hx hy hs hne
  let D := fourierDegree f + 1 - a
  have env := rank_envelope f (!b) (rank (!b)) (ri (!b)) a (floor (!b)) v hv
  change (marks (!b) v).card + 1 ≤ a + (rank (!b) v + 1) * D at env
  have hm := Nat.mul_le_mul_right D (show rank (!b) v + 1 ≤ h from rc (!b) v hv)
  have hf := floor (!b) v hv
  have ha : a ≤ fourierDegree f + 1 := by
    by_contra! hn
    have hd : D = 0 := Nat.sub_eq_zero_of_le hn.le
    rw [hd, Nat.mul_zero, Nat.add_zero] at env
    omega
  have hs : (marks (!b) v).card + a = Fintype.card ι := by
    rw [marks_compl, Finset.card_compl, he]
    have hle := Finset.card_le_univ (marks b v)
    omega
  have hma := Nat.mul_le_mul_right a hh
  have hd : a + D = fourierDegree f + 1 := by dsimp [D]; omega
  calc
    Fintype.card ι + 1 ≤ h*a + h*D := by omega
    _ = h * (fourierDegree f + 1) := by rw [← Nat.mul_add, hd]

noncomputable def pivot {n : ℕ} (f : Cube (Fin (n+1)) → ℝ) (x : Cube (Fin n)) : ℝ :=
  f (Fin.cons false x) - f (Fin.cons true x)

private def splitFin (n : ℕ) : Cube (Fin (n+1)) ≃ Bool × Cube (Fin n) where
  toFun x := (x 0, fun i => x i.succ)
  invFun z := Fin.cons z.1 z.2
  left_inv x := by funext i; refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  right_inv z := by cases z; rfl

private theorem pivot_degree {n : ℕ} (f : Cube (Fin (n+1)) → ℝ) :
    fourierDegree (pivot f) ≤ fourierDegree f - 1 := by
  classical
  apply Finset.sup_le
  intro S hs
  have hn := (Finset.mem_filter.mp hs).2
  by_contra! h
  let U := S.map (Fin.succEmb n)
  have h0 : (0 : Fin (n+1)) ∉ U := by simp [U]
  have hsz : (insert (0 : Fin (n+1)) U).card = S.card + 1 := by
    rw [Finset.card_insert_of_notMem h0]; simp [U]
  have hz := raw_high f (insert 0 U) (by rw [hsz]; omega)
  have hc (b : Bool) (x : Cube (Fin n)) :
      character (insert 0 U) (Fin.cons b x) = sign b * character S x := by
    rw [ch_ins h0]
    simp [character, U, Finset.prod_map]
  have rawEq : raw f (insert 0 U) = raw (pivot f) S := by
    let G (x : Cube (Fin (n+1))) := f x * character (insert 0 U) x
    change (∑ x, G x) = _
    rw [← (splitFin n).symm.sum_comp G, Fintype.sum_prod_type, Fintype.sum_bool]
    change (∑ x : Cube (Fin n), f (Fin.cons _ x) * character (insert 0 U) (Fin.cons _ x)) +
      (∑ x : Cube (Fin n), f (Fin.cons _ x) * character (insert 0 U) (Fin.cons _ x)) = _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    simp [hc, pivot, sign] <;> ring
  apply hn
  rw [coeffAvg (inferInstance : Fintype (Cube (Fin n))), average]
  change _ * raw (pivot f) S = 0
  rw [← rawEq, hz, mul_zero]

/-- A height-`h` nonzero pivot on an `n+1` bit cube gives `n+1 ≤ h*d`.
The pivot may have either sign and may have zero mean. -/
theorem pivot_height_dimension {n : ℕ} (f : Cube (Fin (n+1)) → ℝ)
    (hd : 0 < fourierDegree f) (hn : ∃ x, pivot f x ≠ 0)
    (h : ℕ) (hh : 2 ≤ h) (r : Cube (Fin n) → ℕ)
    (cap : ∀ x, pivot f x ≠ 0 → r x < h)
    (inc : ∀ x y, pivot f x ≠ 0 → pivot f y ≠ 0 →
      marks true x ⊆ marks true y → x ≠ y → r x < r y) :
    n + 1 ≤ h * fourierDegree f := by
  have H := support_height (pivot f) hn h hh r cap inc
  rw [Fintype.card_fin] at H
  have hp := pivot_degree f
  exact H.trans (Nat.mul_le_mul_left h (by omega))

theorem pivot_height_singletons {n : ℕ} (f : Cube (Fin (n+1)) → ℝ)
    (hf : IsBoolean f) (hn : ∃ x, pivot f x ≠ 0)
    (h : ℕ) (hh : 2 ≤ h) (r : Cube (Fin n) → ℕ)
    (cap : ∀ x, pivot f x ≠ 0 → r x < h)
    (inc : ∀ x y, pivot f x ≠ 0 → pivot f y ≠ 0 →
      marks true x ⊆ marks true y → x ≠ y → r x < r y) :
    singletonSum f ≤ Real.sqrt (h * fourierDegree f : ℕ) := by
  classical
  by_cases hd : fourierDegree f = 0
  · have hz (i : Fin (n+1)) : fourierCoeff f {i} = 0 := by
      by_contra q
      have hle : ({i} : Finset (Fin (n+1))).card ≤ fourierDegree f :=
        Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, q⟩)
      simp [hd] at hle
    simp [singletonSum, hz, hd]
  have hm := pivot_height_dimension f (Nat.pos_of_ne_zero hd) hn h hh r cap inc
  let c (i : Fin (n+1)) := fourierCoeff f {i}
  have HB := cut_bessel f hf (Finset.univ.image (fun i : Fin (n+1) => ({i} : Finset _)))
  rw [Finset.sum_image (fun i _ j _ he => by simpa using he)] at HB
  change (∑ i, (c i)^2) ≤ 1 at HB
  let m : ℝ := n + 1
  let L : ℝ := ∑ i, c i
  have hm0 : 0 < m := by dsimp [m]; positivity
  have H : 0 ≤ ∑ i : Fin (n+1), ((c i)^2 - 2*(L/m)*c i + (L/m)^2) := by
    apply Finset.sum_nonneg
    intro i _
    nlinarith only [sq_nonneg (c i - L/m)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at H
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at H
  change 0 ≤ (∑ i, (c i)^2) - 2*(L/m)*L + m*(L/m)^2 at H
  have he : 2*(L/m)*L - m*(L/m)^2 = L^2/m := by
    field_simp [hm0.ne'] <;> ring
  have hsq := (div_le_iff₀ hm0).mp (show L^2/m ≤ 1 by linarith only [he, H, HB])
  have hdim : m ≤ ((h * fourierDegree f : ℕ) : ℝ) := by
    dsimp [m]
    exact_mod_cast hm
  change L ≤ _
  by_contra! hlt
  have hz := mul_self_lt_mul_self (Real.sqrt_nonneg _) hlt
  nlinarith only [hsq, hdim, hz,
    Real.sq_sqrt (Nat.cast_nonneg (h * fourierDegree f) : (0:ℝ) ≤ (h * fourierDegree f : ℕ))]

end ChainHeight
```
