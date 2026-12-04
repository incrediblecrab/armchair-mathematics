```lean
set_option maxHeartbeats 1000000 in
theorem thinnedReplica_smallBall
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (w v : (i : ι) → Ω i → ℝ) (hw : ∀ i z, 0 ≤ w i z)
    (t h : ℝ) (hh : 0 < h) :
    let W (x : (i : ι) → Ω i) := ∏ i, w i (x i)
    let S (b : ι → Bool) (x : (i : ι) → Ω i) :=
      ∑ i, if b i then v i (x i) else 0
    (Fintype.card (ι → Bool) : ℝ) *
        ((∑ x, W x * (if |(∑ i, v i (x i)) - t| ≤ h then 1 else 0)) *
          ∑ y, W y) ≤
      2 * ∑ b : ι → Bool, ∑ x, ∑ y, W x * W y *
        (if |S b x - S b y| < 2 * h then 1 else 0) := by
  classical
  let V := (i : ι) → Ω i
  let W (x : V) := ∏ i, w i (x i)
  let S (b : ι → Bool) (x : V) := ∑ i, if b i then v i (x i) else 0
  let T (x : V) := ∑ i, v i (x i)
  let av (K : V → V → ℝ) := ∑ x, ∑ y, W x * W y * K x y
  have hW (x : V) : 0 ≤ W x := Finset.prod_nonneg fun i _ => hw i (x i)
  have av_mono {K L : V → V → ℝ} (hle : ∀ x y, K x y ≤ L x y) :
      av K ≤ av L := by
    apply Finset.sum_le_sum
    intro x _
    exact Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (hle x y) (mul_nonneg (hW x) (hW y))
  have av_add (K L : V → V → ℝ) :
      av (fun x y => K x y + L x y) = av K + av L := by
    simp only [av, mul_add, Finset.sum_add_distrib]

  -- Two staggered partitions into bins of width 2h cover all pairs at distance ≤ h.
  let bin (k : ℤ) (u : ℝ) : ℤ := (⌊u / h⌋ + k) / 2
  have floorL (u : ℝ) : (⌊u / h⌋ : ℝ) * h ≤ u :=
    (le_div_iff₀ hh).mp (Int.floor_le _)
  have floorU (u : ℝ) : u < ((⌊u / h⌋ : ℝ) + 1) * h :=
    (div_lt_iff₀ hh).mp (Int.lt_floor_add_one _)
  have floorStep (u z : ℝ) (huz : u - z ≤ h) : ⌊u / h⌋ ≤ ⌊z / h⌋ + 1 := by
    by_contra! hn
    have hi : ⌊z / h⌋ + 2 ≤ ⌊u / h⌋ := by omega
    have hr : (⌊z / h⌋ : ℝ) + 2 ≤ (⌊u / h⌋ : ℝ) := by exact_mod_cast hi
    linarith only [mul_le_mul_of_nonneg_right hr hh.le, floorL u, floorU z, huz]
  have nearBin {u z : ℝ} (hu : |u - z| ≤ h) :
      bin 0 u = bin 0 z ∨ bin 1 u = bin 1 z := by
    obtain ⟨hl, hr⟩ := abs_le.mp hu
    have h₁ := floorStep u z hr
    have h₂ := floorStep z u (by linarith only [hl])
    dsimp only [bin]
    omega
  have inBin {u z : ℝ} {k : ℤ} (he : bin k u = bin k z) : |u - z| < 2 * h := by
    dsimp only [bin] at he
    have aux (a b : ℝ) (hab : ⌊a / h⌋ ≤ ⌊b / h⌋ + 1) : a - b < 2 * h := by
      have hr : (⌊a / h⌋ : ℝ) ≤ (⌊b / h⌋ : ℝ) + 1 := by exact_mod_cast hab
      linarith only [mul_le_mul_of_nonneg_right hr hh.le, floorU a, floorL b]
    have h₁ := aux u z (by omega)
    have h₂ := aux z u (by omega)
    exact abs_lt.mpr ⟨by linarith only [h₂], h₁⟩

  let hit (f g : V → ℤ) (x y : V) : ℝ := if f x = g y then 1 else 0
  have collision (f g : V → ℤ) : 2 * av (hit f g) ≤ av (hit f f) + av (hit g g) := by
    let keys := Finset.univ.image f ∪ Finset.univ.image g
    let mass (u : V → ℤ) (k : ℤ) := ∑ x, if u x = k then W x else 0
    have regroup (u z : V → ℤ) (hu : ∀ x, u x ∈ keys) :
        av (hit u z) = ∑ k ∈ keys, mass u k * mass z k := by
      calc
        av (hit u z) = ∑ x, ∑ y, ∑ k ∈ keys,
            (if u x = k then W x else 0) * (if z y = k then W y else 0) := by
          apply Finset.sum_congr rfl
          intro x _
          apply Finset.sum_congr rfl
          intro y _
          rw [Finset.sum_eq_single (u x)]
          · by_cases he : u x = z y
            · simp [hit, he]
            · simp [hit, he, Ne.symm he]
          · intro k _ hne
            simp [Ne.symm hne]
          · intro hn
            exact (hn (hu x)).elim
        _ = ∑ x, ∑ k ∈ keys, ∑ y,
            (if u x = k then W x else 0) * (if z y = k then W y else 0) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_comm]
        _ = ∑ k ∈ keys, mass u k * mass z k := by
          rw [Finset.sum_comm]
          simp only [mass, Finset.sum_mul, Finset.mul_sum]
    have hf (x : V) : f x ∈ keys :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem f (Finset.mem_univ x))
    have hg (x : V) : g x ∈ keys :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem g (Finset.mem_univ x))
    rw [regroup f g hf, regroup f f hf, regroup g g hg, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    nlinarith only [sq_nonneg (mass f k - mass g k)]

  have splitCompare (A B : V → ℝ) :
      av (fun x y => if |A x - B y| ≤ h then 1 else 0) ≤
        av (fun x y => if |A x - A y| < 2 * h then 1 else 0) +
        av (fun x y => if |B x - B y| < 2 * h then 1 else 0) := by
    let f (k : ℤ) (x : V) := bin k (A x)
    let g (k : ℤ) (x : V) := bin k (B x)
    have crossBound : av (fun x y => if |A x - B y| ≤ h then 1 else 0) ≤
        av (hit (f 0) (g 0)) + av (hit (f 1) (g 1)) := by
      rw [← av_add]
      apply av_mono
      intro x y
      by_cases hc : |A x - B y| ≤ h
      · rcases nearBin hc with he | he
        · change f 0 x = g 0 y at he
          simp only [if_pos hc, hit, if_pos he]
          split_ifs <;> norm_num
        · change f 1 x = g 1 y at he
          simp only [if_pos hc, hit, if_pos he]
          split_ifs <;> norm_num
      · simp only [if_neg hc, hit]
        split_ifs <;> norm_num
    have diag (U : V → ℝ) (k : ℤ) :
        av (hit (fun x => bin k (U x)) (fun x => bin k (U x))) ≤
        av (fun x y => if |U x - U y| < 2 * h then 1 else 0) := by
      apply av_mono
      intro x y
      by_cases he : bin k (U x) = bin k (U y)
      · simp [hit, he, inBin he]
      · simp only [hit, if_neg he]
        split_ifs <;> norm_num
    have c₀ := collision (f 0) (g 0)
    have c₁ := collision (f 1) (g 1)
    dsimp only [f, g] at crossBound c₀ c₁
    linarith only [crossBound, c₀, c₁, diag A 0, diag A 1, diag B 0, diag B 1]

  -- For a fixed mask, swapping the complementary coordinates of two replicas
  -- preserves their product weight and makes the two partial sums independent.
  let neg (b : ι → Bool) := fun i => !(b i)
  let pick (b : ι → Bool) (x y : V) : V := fun i => if b i then x i else y i
  have totalPick (b : ι → Bool) (x y : V) :
      T (pick b x y) = S b x + S (neg b) y := by
    dsimp only [T, S]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases hb : b i <;> simp [pick, neg, hb]
  have undo (b : ι → Bool) (x y : V) : pick b (pick b x y) (pick b y x) = x := by
    funext i
    cases hb : b i <;> simp [pick, hb]
  have weightPick (b : ι → Bool) (x y : V) :
      W (pick b x y) * W (pick b y x) = W x * W y := by
    dsimp only [W]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    cases hb : b i <;> simp [pick, hb, mul_comm]
  let swapMask (b : ι → Bool) : (V × V) ≃ (V × V) :=
    { toFun := fun z => (pick b z.1 z.2, pick b z.2 z.1)
      invFun := fun z => (pick b z.1 z.2, pick b z.2 z.1)
      left_inv := by
        rintro ⟨x, y⟩
        exact Prod.ext (undo b x y) (undo b y x)
      right_inv := by
        rintro ⟨x, y⟩
        exact Prod.ext (undo b x y) (undo b y x) }
  let M := (∑ x, W x * (if |T x - t| ≤ h then 1 else 0)) * ∑ y, W y
  let D (b : ι → Bool) := av (fun x y => if |S b x - S b y| < 2 * h then 1 else 0)
  have original (b : ι → Bool) :
      M = av (fun x y => if |S b x - (t - S (neg b) y)| ≤ h then 1 else 0) := by
    let K (z : V × V) := W z.1 * W z.2 * (if |T z.1 - t| ≤ h then 1 else 0)
    have hK : M = ∑ z : V × V, K z := by
      dsimp only [M, K]
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    rw [hK, ← (swapMask b).sum_comp K, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    change W (pick b x y) * W (pick b y x) *
      (if |T (pick b x y) - t| ≤ h then 1 else 0) = _
    rw [weightPick, totalPick, show S b x + S (neg b) y - t =
      S b x - (t - S (neg b) y) by ring]
  have perMask (b : ι → Bool) : M ≤ D b + D (neg b) := by
    rw [original b]
    have hd (x y : V) : |(t - S (neg b) x) - (t - S (neg b) y)| =
        |S (neg b) x - S (neg b) y| := by
      rw [show (t - S (neg b) x) - (t - S (neg b) y) =
        -(S (neg b) x - S (neg b) y) by ring, abs_neg]
    simpa only [D, hd] using splitCompare (S b) (fun y => t - S (neg b) y)
  let e : (ι → Bool) ≃ (ι → Bool) :=
    { toFun := neg
      invFun := neg
      left_inv := by intro b; funext i; simp [neg]
      right_inv := by intro b; funext i; simp [neg] }
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (ι → Bool)))
    (fun b _ => perMask b)
  have perm : (∑ b, D (neg b)) = ∑ b, D b := e.sum_comp D
  rw [Finset.sum_add_distrib, perm, ← two_mul] at hs
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, M, T, D, av] using hs
```
