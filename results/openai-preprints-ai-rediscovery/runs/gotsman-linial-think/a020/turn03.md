```lean
def foldAtBits {n : ℕ} (i j : Fin n) (b : Bool) (x : Cube n) : Cube n :=
  Function.update x i (if b then !(x j) else x j)

private noncomputable def pfDist (a b : ℝ) : ℝ :=
  if a = b then 0 else 1

private noncomputable def pfDir {n : ℕ} (f : Cube n → ℝ) (i : Fin n) : ℝ :=
  ∑ x : Cube n, pfDist (f x) (f (flipAt i x))

private theorem pf_total {n : ℕ} (f : Cube n → ℝ) :
    averageSensitivity f * (2 : ℝ)^n = ∑ i, pfDir f i := by
  classical
  unfold averageSensitivity
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [div_mul_cancel₀ _ (by positivity)]
  calc
    ((sensitiveVertices f i).card : ℝ) =
        ∑ _x ∈ sensitiveVertices f i, (1 : ℝ) := by simp
    _ = pfDir f i := by
      rw [sensitiveVertices, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : f x = f (flipAt i x) <;> simp [pfDist, h]

private theorem pf_back {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext k
  by_cases h : k = i <;> simp [flipAt, h]

private theorem pf_sum_flip {n : ℕ} (i : Fin n) (u : Cube n → ℝ) :
    (∑ x : Cube n, u (flipAt i x)) = ∑ x : Cube n, u x := by
  let e : Cube n ≃ Cube n := ⟨flipAt i, flipAt i, pf_back i, pf_back i⟩
  exact e.sum_comp u

private theorem pf_mass {n : ℕ} (i j : Fin n) (u : Cube n → ℝ) :
    (∑ x : Cube n, u (foldAtBits i j false x)) +
      (∑ x : Cube n, u (foldAtBits i j true x)) = 2 * ∑ x : Cube n, u x := by
  have point (x : Cube n) :
      u (foldAtBits i j false x) + u (foldAtBits i j true x) =
        u x + u (flipAt i x) := by
    by_cases h : x j = x i
    · simp [foldAtBits, flipAt, h]
    · have he : x j = !(x i) := by
        cases hi : x i <;> cases hj : x j <;> simp_all
      simp [foldAtBits, flipAt, he, add_comm]
  rw [← Finset.sum_add_distrib]
  simp_rw [point]
  rw [Finset.sum_add_distrib, pf_sum_flip]
  ring

private theorem pf_step {n : ℕ} (i j k : Fin n) (hij : i ≠ j)
    (b : Bool) (x : Cube n) :
    foldAtBits i j b (flipAt k x) =
      if k = i then foldAtBits i j b x
      else if k = j then flipAt i (flipAt j (foldAtBits i j b x))
      else flipAt k (foldAtBits i j b x) := by
  by_cases hi : k = i
  · subst k
    simp only [if_pos rfl]
    funext l
    by_cases hl : l = i <;> simp [foldAtBits, flipAt, hl, Ne.symm hij]
  · by_cases hj : k = j
    · subst k
      simp only [if_neg (Ne.symm hij), if_pos rfl]
      funext l
      cases b <;> by_cases hl : l = i <;> by_cases hm : l = j <;>
        simp_all [foldAtBits, flipAt, Ne.symm hij]
    · simp only [if_neg hi, if_neg hj]
      funext l
      by_cases hl : l = i <;> by_cases hm : l = k <;>
        simp_all [foldAtBits, flipAt, Ne.symm hi, Ne.symm hj]

private theorem pf_dirs {n : ℕ} (f : Cube n → ℝ) (i j k : Fin n) (hij : i ≠ j) :
    pfDir (fun x => f (foldAtBits i j false x)) k +
      pfDir (fun x => f (foldAtBits i j true x)) k =
        if k = i then 0 else if k = j then
          2 * ∑ x : Cube n, pfDist (f x) (f (flipAt i (flipAt j x)))
        else 2 * pfDir f k := by
  classical
  unfold pfDir
  simp_rw [pf_step i j k hij]
  by_cases hi : k = i
  · simp [hi, pfDist]
  · by_cases hj : k = j
    · simp only [if_neg hi, if_pos hj]
      exact pf_mass i j (fun x => pfDist (f x) (f (flipAt i (flipAt j x))))
    · simp only [if_neg hi, if_neg hj]
      exact pf_mass i j (fun x => pfDist (f x) (f (flipAt k x)))

private theorem pf_triangle {a b c : ℝ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    pfDist b c + 2 * (pfDist a c * pfDist a b) = pfDist a c + pfDist a b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> norm_num [pfDist]

private theorem pf_overlap {n : ℕ} (f : Cube n → ℝ) (i j : Fin n) :
    (∑ x : Cube n, pfDist (f x) (f (flipAt i x)) * pfDist (f x) (f (flipAt j x))) =
      ((sensitiveVertices f i ∩ sensitiveVertices f j).card : ℝ) := by
  classical
  let V := sensitiveVertices f i ∩ sensitiveVertices f j
  have hv : Finset.univ.filter (fun x : Cube n => x ∈ V) = V := by
    ext x
    simp
  calc
    _ = ∑ _x ∈ Finset.univ.filter (fun x : Cube n => x ∈ V), (1 : ℝ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hi : f x = f (flipAt i x) <;>
        by_cases hj : f x = f (flipAt j x) <;>
        simp [V, sensitiveVertices, pfDist, hi, hj]
    _ = _ := by rw [hv]; simp [V]

theorem pairFoldInfluenceLoss {n : ℕ} (f : Cube n → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) (i j : Fin n) (hij : i ≠ j) :
    (averageSensitivity f -
      (averageSensitivity (fun x => f (foldAtBits i j false x)) +
       averageSensitivity (fun x => f (foldAtBits i j true x))) / 2) * (2 : ℝ)^n =
      2 * ((sensitiveVertices f i ∩ sensitiveVertices f j).card : ℝ) := by
  classical
  let F (b : Bool) (x : Cube n) := f (foldAtBits i j b x)
  let D := ∑ x : Cube n, pfDist (f x) (f (flipAt i (flipAt j x)))
  let U := ∑ x : Cube n,
    pfDist (f x) (f (flipAt i x)) * pfDist (f x) (f (flipAt j x))
  have diag : D + 2 * U = pfDir f i + pfDir f j := by
    dsimp only [D, U, pfDir]
    have he := pf_sum_flip j (fun x => pfDist (f (flipAt j x)) (f (flipAt i x)))
    simp only [pf_back] at he
    rw [he, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ =>
      pf_triangle (hf x) (hf (flipAt j x)) (hf (flipAt i x))
  have point (k : Fin n) :
      pfDir (F false) k + pfDir (F true) k +
        (if k = i then 2 * pfDir f i else 0) + (if k = j then 2 * pfDir f j else 0) =
      2 * pfDir f k + (if k = j then 2 * D else 0) := by
    dsimp only [F]
    rw [pf_dirs f i j k hij]
    by_cases hi : k = i
    · subst k
      simp [hij]
    · by_cases hj : k = j
      · subst k
        simp [Ne.symm hij, D, add_comm]
      · simp [hi, hj]
  have hs := congrArg (fun u : Fin n → ℝ => ∑ k, u k) (funext point)
  simp [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have hU : U = ((sensitiveVertices f i ∩ sensitiveVertices f j).card : ℝ) :=
    pf_overlap f i j
  change (averageSensitivity f -
    (averageSensitivity (F false) + averageSensitivity (F true)) / 2) * (2 : ℝ)^n = _
  rw [← hU]
  linarith only [pf_total f, pf_total (F false), pf_total (F true), hs, diag]

noncomputable def foldLocalSensitivity {n : ℕ} (f : Cube n → ℝ) (x : Cube n) : ℝ :=
  ∑ i : Fin n, if f x = f (flipAt i x) then (0 : ℝ) else 1

noncomputable def foldDenseStars {n : ℕ} (f : Cube n → ℝ) (m : ℕ) :
    Finset (Cube n) := by
  classical
  exact Finset.univ.filter fun x => (m : ℝ) + 7 < 8 * foldLocalSensitivity f x

def FoldSignedMinor {n : ℕ} (S : Finset (Fin n)) (φ : Cube n → Cube n) : Prop :=
  ∀ k, ∃ t ∈ S, ∃ b : Bool, ∀ x, φ x k = if b then !(x t) else x t

private theorem pf_star_mass {n : ℕ} (f : Cube n → ℝ) :
    (∑ x, foldLocalSensitivity f x) = averageSensitivity f * (2 : ℝ)^n := by
  change (∑ x : Cube n, ∑ i : Fin n, pfDist (f x) (f (flipAt i x))) = _
  rw [Finset.sum_comm]
  exact (pf_total f).symm

private theorem pf_star_restrict {n : ℕ} (S : Finset (Fin n)) (f : Cube n → ℝ)
    (ho : ∀ i, i ∉ S → ∀ x, f (flipAt i x) = f x) (x : Cube n) :
    (∑ i ∈ S, pfDist (f x) (f (flipAt i x))) = foldLocalSensitivity f x := by
  classical
  change _ = ∑ i : Fin n, pfDist (f x) (f (flipAt i x))
  apply Finset.sum_subset (Finset.subset_univ S)
  intro i _ hi
  simp [pfDist, ho i hi x]

private theorem pf_star_cap {n : ℕ} (S : Finset (Fin n)) (f : Cube n → ℝ)
    (ho : ∀ i, i ∉ S → ∀ x, f (flipAt i x) = f x) (x : Cube n) :
    foldLocalSensitivity f x ≤ S.card := by
  rw [← pf_star_restrict S f ho x]
  calc
    _ ≤ ∑ _i ∈ S, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      unfold pfDist
      split <;> norm_num
    _ = _ := by simp

private theorem pf_dense {n : ℕ} (S : Finset (Fin n)) (f : Cube n → ℝ)
    (hm : 2 ≤ S.card) (ho : ∀ i, i ∉ S → ∀ x, f (flipAt i x) = f x)
    (hp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      averageSensitivity f * (2 : ℝ)^n ≤
        4 * (S.card : ℝ) * ((sensitiveVertices f i ∩ sensitiveVertices f j).card : ℝ)) :
    averageSensitivity f * (2 : ℝ)^n ≤
      7 * (S.card : ℝ) * ((foldDenseStars f S.card).card : ℝ) := by
  classical
  let A := averageSensitivity f * (2 : ℝ)^n
  let M : ℝ := S.card
  let a (i : Fin n) (x : Cube n) := pfDist (f x) (f (flipAt i x))
  let s := foldLocalSensitivity f
  let H := foldDenseStars f S.card
  have hstar (x : Cube n) : (∑ i ∈ S, a i x) = s x := pf_star_restrict S f ho x
  have hmass : (∑ x, s x) = A := pf_star_mass f
  have htot : (∑ i ∈ S, ∑ x, a i x) = A := by
    rw [Finset.sum_comm]
    simpa only [hstar] using hmass
  have hidem (i : Fin n) (x : Cube n) : a i x * a i x = a i x := by
    by_cases h : f x = f (flipAt i x) <;> simp [a, pfDist, h]
  have hpairs (i : Fin n) (hi : i ∈ S) (j : Fin n) (hj : j ∈ S) :
      A ≤ 4 * M * (∑ x, a i x * a j x) +
        (if j = i then A - 4 * M * (∑ x, a i x) else 0) := by
    by_cases h : j = i
    · subst j
      simp [hidem] <;> linarith
    · rw [if_neg h, add_zero]
      dsimp only [a]
      rw [pf_overlap]
      exact hp i hi j hj (Ne.symm h)
  have hrw (i : Fin n) : (∑ j ∈ S, ∑ x, a i x * a j x) = ∑ x, a i x * s x := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hstar]
  have hrow (i : Fin n) (hi : i ∈ S) :
      M * A ≤ 4 * M * (∑ x, a i x * s x) + (A - 4 * M * ∑ x, a i x) := by
    have hr := Finset.sum_le_sum (s := S) (fun j hj => hpairs i hi j hj)
    simpa [Finset.sum_add_distrib, ← Finset.mul_sum, nsmul_eq_mul, hi, hrw, M] using hr
  have hsecond : (∑ i ∈ S, ∑ x, a i x * s x) = ∑ x, (s x)^2 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hstar, pow_two]
  have hraw := Finset.sum_le_sum (s := S) (fun i hi => hrow i hi)
  have hmult : M * (M * A) ≤
      4 * M * (∑ x, (s x)^2) + (M * A - 4 * M * A) := by
    simpa [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      nsmul_eq_mul, hsecond, htot, mul_assoc, M] using hraw
  have hM : 2 ≤ M := by dsimp [M]; exact_mod_cast hm
  have hmom : (M + 3) * A ≤ 4 * ∑ x, (s x)^2 := by
    apply (mul_le_mul_iff_of_pos_left (show 0 < M by linarith)).mp
    linarith only [hmult]
  have hs0 (x : Cube n) : 0 ≤ s x := by
    rw [← hstar]
    apply Finset.sum_nonneg
    intro i _
    dsimp only [a, pfDist]
    split <;> norm_num
  have hcap (x : Cube n) : s x ≤ M := pf_star_cap S f ho x
  have hmem (x : Cube n) : x ∈ H ↔ M + 7 < 8 * s x := by
    simp [H, foldDenseStars, M, s]
  have hupper (x : Cube n) : 8 * (s x)^2 ≤ (M + 7) * s x +
      7 * (M - 1) * M * (if x ∈ H then (1 : ℝ) else 0) := by
    by_cases h : x ∈ H
    · rw [if_pos h, mul_one]
      have h₁ := mul_le_mul_of_nonneg_right (hcap x) (hs0 x)
      have h₂ := mul_le_mul_of_nonneg_left (hcap x) (show 0 ≤ M-1 by linarith)
      nlinarith only [h₁, h₂]
    · have hl : 8 * s x ≤ M + 7 := le_of_not_gt fun hh => h ((hmem x).2 hh)
      rw [if_neg h, mul_zero, add_zero]
      nlinarith only [mul_le_mul_of_nonneg_right hl (hs0 x)]
  have hcnt : (∑ x : Cube n, if x ∈ H then (1 : ℝ) else 0) = (H.card : ℝ) := by
    have he : Finset.univ.filter (fun x : Cube n => x ∈ H) = H := by ext x; simp
    calc
      _ = ∑ _x ∈ Finset.univ.filter (fun x : Cube n => x ∈ H), (1 : ℝ) := by
        rw [Finset.sum_filter]
      _ = _ := by rw [he]; simp
  have hlim := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n)))
    (fun x _ => hupper x)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hmass, hcnt] at hlim
  change A ≤ 7 * M * (H.card : ℝ)
  apply (mul_le_mul_iff_of_pos_left (show 0 < M-1 by linarith)).mp
  linarith only [hmom, hlim]

private theorem pf_minor_fold {n : ℕ} {S : Finset (Fin n)} {φ : Cube n → Cube n}
    (hu : FoldSignedMinor S φ) (i j : Fin n) (hj : j ∈ S) (hij : i ≠ j) (b : Bool) :
    FoldSignedMinor (S.erase i) (φ ∘ foldAtBits i j b) := by
  intro k
  obtain ⟨t, ht, c, he⟩ := hu k
  by_cases h : t = i
  · subst t
    refine ⟨j, Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩, (if c then !b else b), ?_⟩
    intro x
    cases c <;> cases b <;> simp [Function.comp_apply, he, foldAtBits]
  · refine ⟨t, Finset.mem_erase.mpr ⟨h, ht⟩, c, ?_⟩
    intro x
    simp [Function.comp_apply, he, foldAtBits, h]

private theorem pf_sqrt_drop {m l : ℕ} (hs : l + 1 = m) {B I F : ℝ}
    (hB : 0 ≤ B) (hI : B * Real.sqrt (m : ℝ) ≤ I)
    (hF : F ≤ B * Real.sqrt (l : ℝ)) :
    I ≤ 2 * (m : ℝ) * (I-F) := by
  have he : (l : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hs
  have hl : 0 ≤ (l : ℝ) := by positivity
  have hm : 0 ≤ (m : ℝ) := by positivity
  have hxy : 2 * Real.sqrt (m : ℝ) * Real.sqrt (l : ℝ) ≤ 2*(m : ℝ)-1 := by
    nlinarith only [sq_nonneg (Real.sqrt (m : ℝ) - Real.sqrt (l : ℝ)),
      Real.sq_sqrt hm, Real.sq_sqrt hl, he]
  have hx : 2*(m : ℝ)*Real.sqrt (l : ℝ) ≤ (2*(m : ℝ)-1)*Real.sqrt (m : ℝ) := by
    calc
      _ = 2*(Real.sqrt (m : ℝ))^2*Real.sqrt (l : ℝ) := by rw [Real.sq_sqrt hm]
      _ = (2*Real.sqrt (m : ℝ)*Real.sqrt (l : ℝ))*Real.sqrt (m : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hxy (Real.sqrt_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left hF (show 0 ≤ 2*(m : ℝ) by positivity),
    mul_le_mul_of_nonneg_left hx hB,
    mul_le_mul_of_nonneg_left hI (show 0 ≤ 2*(m : ℝ)-1 by linarith)]

/-- A violation of a square-root influence bound has a signed variable-identification
minor on `m` active coordinates in which the probability of local sensitivity
greater than `(m+7)/8` exceeds `B/(7*sqrt m)`. -/
theorem signedMinorStarWitness {n : ℕ} (f : Cube n → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) (B : ℝ) (hB : 1 ≤ B)
    (hbad : B * Real.sqrt (n : ℝ) < averageSensitivity f) :
    ∃ (S : Finset (Fin n)) (φ : Cube n → Cube n),
      2 ≤ S.card ∧ FoldSignedMinor S φ ∧
        B * (2 : ℝ)^n <
          7 * Real.sqrt (S.card : ℝ) * ((foldDenseStars (f ∘ φ) S.card).card : ℝ) := by
  classical
  let Bad (k : ℕ) := ∃ (S : Finset (Fin n)) (φ : Cube n → Cube n),
    S.card = k ∧ FoldSignedMinor S φ ∧
      B * Real.sqrt (k : ℝ) < averageSensitivity (f ∘ φ)
  have hex : ∃ k, Bad k := by
    refine ⟨n, Finset.univ, id, by simp, ?_, hbad⟩
    intro r
    exact ⟨r, Finset.mem_univ _, false, fun _ => rfl⟩
  obtain ⟨S, φ, hk, hu, hb⟩ := (Nat.find_spec hex : Bad (Nat.find hex))
  let g : Cube n → ℝ := f ∘ φ
  have hI : B * Real.sqrt (S.card : ℝ) < averageSensitivity g := by
    simpa only [hk, g] using hb
  have ho (i : Fin n) (hi : i ∉ S) (x : Cube n) : g (flipAt i x) = g x := by
    apply congrArg f
    funext k
    obtain ⟨t, ht, c, he⟩ := hu k
    have ht' : t ≠ i := by rintro rfl; exact hi ht
    simp only [he, flipAt, Function.update_of_ne ht']
  have hmax : averageSensitivity g ≤ S.card := by
    apply (mul_le_mul_iff_of_pos_right (show 0 < (2 : ℝ)^n by positivity)).mp
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n)))
      (fun x _ => pf_star_cap S g ho x)
    rw [pf_star_mass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
    calc
      _ ≤ (Fintype.card (Cube n) : ℝ) * (S.card : ℝ) := hh
      _ = _ := by simp [Cube, mul_comm]
  have htwo : 2 ≤ S.card := by
    by_contra! h
    have hz : S.card = 0 ∨ S.card = 1 := by omega
    rcases hz with hz | hz <;> rw [hz] at hI hmax <;> norm_num at hI hmax <;> linarith
  have hfold (i j : Fin n) (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) (b : Bool) :
      averageSensitivity (fun x => g (foldAtBits i j b x)) ≤
        B * Real.sqrt ((S.erase i).card : ℝ) := by
    by_contra! hh
    have hminor : Bad (S.erase i).card :=
      ⟨S.erase i, φ ∘ foldAtBits i j b, rfl, pf_minor_fold hu i j hj hij b, hh⟩
    have hmin := Nat.find_min' hex hminor
    have hsize := Finset.card_erase_of_mem hi
    omega
  have hbig := pf_dense S g htwo ho (by
    intro i hi j hj hij
    have heq : (S.erase i).card + 1 = S.card := by
      have he := Finset.card_erase_of_mem hi
      omega
    have havg : (averageSensitivity (fun x => g (foldAtBits i j false x)) +
        averageSensitivity (fun x => g (foldAtBits i j true x))) / 2 ≤
        B * Real.sqrt ((S.erase i).card : ℝ) := by
      linarith only [hfold i j hi hj hij false, hfold i j hi hj hij true]
    have hd := pf_sqrt_drop heq (show 0 ≤ B by linarith) hI.le havg
    have he := pairFoldInfluenceLoss g (fun x => hf (φ x)) i j hij
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right hd (show 0 ≤ (2 : ℝ)^n by positivity)
      _ = _ := by rw [mul_assoc, he]; ring)
  refine ⟨S, φ, htwo, hu, ?_⟩
  have hm : 0 < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  apply (mul_lt_mul_iff_of_pos_right (Real.sqrt_pos.2 hm)).mp
  change B * (2 : ℝ)^n * Real.sqrt (S.card : ℝ) <
    7 * Real.sqrt (S.card : ℝ) * ((foldDenseStars g S.card).card : ℝ) * Real.sqrt (S.card : ℝ)
  calc
    _ = B * Real.sqrt (S.card : ℝ) * (2 : ℝ)^n := by ring
    _ < _ := (mul_lt_mul_of_pos_right hI (show 0 < (2 : ℝ)^n by positivity)).trans_le hbig
    _ = 7 * (Real.sqrt (S.card : ℝ))^2 * ((foldDenseStars g S.card).card : ℝ) := by
      rw [Real.sq_sqrt hm.le]
    _ = _ := by ring
```
