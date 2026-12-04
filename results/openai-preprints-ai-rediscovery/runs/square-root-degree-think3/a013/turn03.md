```lean
namespace SingletonRepair

noncomputable def patch {ι : Type*} [Fintype ι] (g : Cube ι → ℝ)
    (v : ι → ℤ) (x : Cube ι) : ℝ :=
  g x + ∑ i, (v i : ℝ) * character {i} x

private theorem coeff_patch {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Cube ι → ℝ) (v : ι → ℤ) (s : Finset ι) :
    fourierCoeff (patch g v) s = fourierCoeff g s +
      ∑ i, if ({i} : Finset ι) = s then (v i : ℝ) else 0 := by
  classical
  have add (a b : Cube ι → ℝ) :
      fourierCoeff (fun x => a x + b x) s = fourierCoeff a s + fourierCoeff b s := by
    simp only [coeffAvg (inferInstance : Fintype (Cube ι)), average, add_mul,
      Finset.sum_add_distrib, mul_add]
  unfold patch
  rw [add, pack_coeff_sum]
  simp only [pack_coeff_scale, pack_coeff_ch, mul_ite, mul_one, mul_zero]

private theorem odd_patch {ι : Type*} [Fintype ι] (g : Cube ι → ℝ)
    (hg : ∀ x, ∃ k : ℤ, g x = 2 * (k : ℝ) + 1)
    (v : ι → ℤ) (hv : ∑ i, v i = 0) (x : Cube ι) :
    ∃ k : ℤ, patch g v x = 2 * (k : ℝ) + 1 := by
  classical
  obtain ⟨k, hk⟩ := hg x
  let b (i : ι) : ℤ := if x i then -v i else 0
  have he (i : ι) : (v i : ℝ) * character {i} x = (v i : ℝ) + 2 * (b i : ℝ) := by
    cases h : x i <;> simp [character, sign, b, h] <;> ring
  have hvr : (∑ i, (v i : ℝ)) = 0 := by exact_mod_cast hv
  refine ⟨k + ∑ i, b i, ?_⟩
  simp only [patch, he, hk, Finset.sum_add_distrib, ← Finset.mul_sum, hvr,
    zero_add, Int.cast_add, Int.cast_sum] <;> ring

private theorem odd_energy {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ)
    (ho : ∀ x, ∃ k : ℤ, f x = 2 * (k : ℝ) + 1) :
    IsBoolean f ↔ average (fun x => f x * f x) ≤ 1 := by
  classical
  have hn : (0 : ℝ) < Fintype.card α := by positivity
  have lo (x : α) : 1 ≤ f x * f x := by
    obtain ⟨k, hk⟩ := ho x
    have hp := sq_pos_of_ne_zero (show (2*k+1 : ℤ) ≠ 0 by omega)
    have h : (1 : ℤ) ≤ (2*k+1)^2 := by omega
    rw [hk]
    simpa only [pow_two] using
      (show (1 : ℝ) ≤ (2*(k : ℝ)+1)^2 by exact_mod_cast h)
  constructor
  · intro hb
    have h (x : α) : f x * f x = 1 := by
      rcases hb x with he | he <;> rw [he] <;> norm_num
    simp [average, h, nsmul_eq_mul, hn.ne']
  · intro he
    have H := mul_le_mul_of_nonneg_left he hn.le
    unfold average at H
    rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul, mul_one] at H
    have hz : (∑ x, (f x * f x - 1)) = 0 := by
      apply le_antisymm _ (Finset.sum_nonneg fun x _ => sub_nonneg.mpr (lo x))
      rw [Finset.sum_sub_distrib, sub_nonpos]
      simpa using H
    intro x
    have hx := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ (Finset.univ : Finset α)) => sub_nonneg.mpr (lo j))).mp
      hz x (Finset.mem_univ x)
    have hp : (f x + 1) * (f x - 1) = 0 := by nlinarith only [hx]
    rcases mul_eq_zero.mp hp with h | h
    · exact Or.inl (by linarith only [h])
    · exact Or.inr (by linarith only [h])

private theorem patch_energy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Cube ι → ℝ) (v : ι → ℤ) :
    average (fun x => patch g v x * patch g v x) =
      average (fun x => g x * g x) +
        ∑ i, ((fourierCoeff g {i} + (v i : ℝ))^2 - (fourierCoeff g {i})^2) := by
  classical
  let b (x : Cube ι) := ∑ i, (v i : ℝ) * character {i} x
  have inner (h : Cube ι → ℝ) :
      average (fun x => b x * h x) = ∑ i, (v i : ℝ) * fourierCoeff h {i} := by
    calc
      _ = average (fun x => ∑ i, (v i : ℝ) * (h x * character {i} x)) := by
        apply congrArg average
        funext x
        dsimp only [b]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by
        rw [cut_avg_sum Finset.univ (fun i x => (v i : ℝ) * (h x * character {i} x))]
        exact Finset.sum_congr rfl fun i _ => by
          rw [cut_avg_scale, coeffAvg (inferInstance : Fintype (Cube ι)) h {i}]
  have cb (i : ι) : fourierCoeff b {i} = (v i : ℝ) := by
    dsimp only [b]
    rw [pack_coeff_sum]
    simp [pack_coeff_scale, pack_coeff_ch, mul_ite]
  have add (h k : Cube ι → ℝ) :
      average (fun x => h x + k x) = average h + average k := by
    simp only [average, Finset.sum_add_distrib, mul_add]
  have pt (x : Cube ι) : patch g v x * patch g v x =
      g x * g x + (2 * (b x * g x) + b x * b x) := by
    change (g x + b x) * (g x + b x) = _
    ring
  simp_rw [pt]
  rw [add (fun x => g x * g x) (fun x => 2 * (b x * g x) + b x * b x),
    add (fun x => 2 * (b x * g x)) (fun x => b x * b x),
    cut_avg_scale 2 (fun x => b x * g x), inner g, inner b]
  simp_rw [cb]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply congrArg (average (fun x => g x * g x) + ·)
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem nearest (r : ℝ) (hr : |r| ≤ 1/2) (z : ℤ) :
    r^2 ≤ (r + (z : ℝ))^2 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hr
  rcases lt_trichotomy z 0 with h | h | h
  · have h' : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    nlinarith only [mul_nonneg (show 0 ≤ -(z : ℝ) by linarith)
      (show 0 ≤ -(z : ℝ) - 2*r by linarith)]
  · subst z
    simp
  · have h' : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
    nlinarith only [mul_nonneg (show 0 ≤ (z : ℝ) by linarith)
      (show 0 ≤ (z : ℝ) + 2*r by linarith)]

theorem optimal_singleton_completion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Cube ι → ℝ) (hg : ∀ x, ∃ k : ℤ, g x = 2 * (k : ℝ) + 1)
    (v : ι → ℤ) (hv : ∑ i, v i = 0) (m : ℝ)
    (hnear : ∀ i, |fourierCoeff g {i} + (v i : ℝ) - m| ≤ 1/2) :
    ((∃ w : ι → ℤ, (∑ i, w i) = 0 ∧ IsBoolean (patch g w)) ↔
      IsBoolean (patch g v)) ∧
    (IsBoolean (patch g v) ↔
      average (fun x => g x * g x) +
        ∑ i, ((fourierCoeff g {i} + (v i : ℝ))^2 - (fourierCoeff g {i})^2) ≤ 1) ∧
    singletonSum (patch g v) = singletonSum g ∧
    ∀ s : Finset ι, s.card ≠ 1 → fourierCoeff (patch g v) s = fourierCoeff g s := by
  classical
  have test (w : ι → ℤ) (hw : ∑ i, w i = 0) := odd_energy (patch g w) (odd_patch g hg w hw)
  refine ⟨⟨?_, fun hb => ⟨v, hv, hb⟩⟩, ?_, ?_, ?_⟩
  · rintro ⟨w, hw, hb⟩
    apply (test v hv).mpr
    apply le_trans _ ((test w hw).mp hb)
    rw [patch_energy, patch_energy]
    refine add_le_add (le_refl _) ?_
    have step (i : ι) :
        (fourierCoeff g {i} + (v i : ℝ))^2 - (fourierCoeff g {i})^2 ≤
          ((fourierCoeff g {i} + (w i : ℝ))^2 - (fourierCoeff g {i})^2) +
            2*m*((v i : ℝ) - (w i : ℝ)) := by
      have H := nearest _ (hnear i) (w i - v i)
      push_cast at H
      nlinarith only [H]
    have hvr : (∑ i, (v i : ℝ)) = 0 := by exact_mod_cast hv
    have hwr : (∑ i, (w i : ℝ)) = 0 := by exact_mod_cast hw
    have van : (∑ i, 2*m*((v i : ℝ) - (w i : ℝ))) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hvr, hwr]
      ring
    have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)
    simpa only [Finset.sum_add_distrib, van, add_zero] using H
  · simpa only [patch_energy] using test v hv
  · have hvr : (∑ i, (v i : ℝ)) = 0 := by exact_mod_cast hv
    simp [singletonSum, coeff_patch, Finset.sum_add_distrib, hvr]
  · intro s hs
    have hn (i : ι) : ({i} : Finset ι) ≠ s := by
      rintro rfl
      exact hs (Finset.card_singleton i)
    simp [coeff_patch, hn]

private theorem raise_min {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : ι → ℝ) (v : ι → ℤ)
    (hv : ∀ i j, a i + (v i : ℝ) ≤ a j + (v j : ℝ) + 1) :
    ∃ w : ι → ℤ, (∑ i, w i) = (∑ i, v i) + 1 ∧
      ∀ i j, a i + (w i : ℝ) ≤ a j + (w j : ℝ) + 1 := by
  classical
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image (Finset.univ : Finset ι)
    (fun i => a i + (v i : ℝ)) Finset.univ_nonempty
  let w (i : ι) := v i + if i = k then 1 else 0
  refine ⟨w, by simp [w, Finset.sum_add_distrib], ?_⟩
  intro i j
  by_cases hi : i = k
  · subst i
    have h := hk j (Finset.mem_univ j)
    by_cases hj : j = k
    · subst j; linarith
    · simp [w, hj] <;> linarith
  · have h := hv i j
    by_cases hj : j = k
    · subst j; simp [w, hi] <;> linarith
    · simpa [w, hi, hj] using h

private theorem raise_many {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : ι → ℝ) (v : ι → ℤ)
    (hv : ∀ i j, a i + (v i : ℝ) ≤ a j + (v j : ℝ) + 1) (t : ℕ) :
    ∃ w : ι → ℤ, (∑ i, w i) = (∑ i, v i) + (t : ℤ) ∧
      ∀ i j, a i + (w i : ℝ) ≤ a j + (w j : ℝ) + 1 := by
  induction t with
  | zero => exact ⟨v, by simp, hv⟩
  | succ t ih =>
    obtain ⟨u, hu, hb⟩ := ih
    obtain ⟨w, hw, hc⟩ := raise_min a u hb
    exact ⟨w, by omega, hc⟩

theorem exists_balanced_rounding {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : ι → ℝ) (K : ℤ) :
    ∃ (v : ι → ℤ) (m : ℝ), (∑ i, v i) = K ∧
      ∀ i, |a i + (v i : ℝ) - m| ≤ 1/2 := by
  classical
  let u (i : ι) : ℤ := -⌊a i⌋
  have u0 (i : ι) : 0 ≤ a i + (u i : ℝ) := by
    simp only [u, Int.cast_neg]
    linarith [Int.floor_le (a i)]
  have u1 (i : ι) : a i + (u i : ℝ) < 1 := by
    simp only [u, Int.cast_neg]
    linarith [Int.lt_floor_add_one (a i)]
  have hu (i j : ι) : a i + (u i : ℝ) ≤ a j + (u j : ℝ) + 1 := by
    linarith [u1 i, u0 j]
  suffices H : ∃ v : ι → ℤ, (∑ i, v i) = K ∧
      ∀ i j, a i + (v i : ℝ) ≤ a j + (v j : ℝ) + 1 by
    obtain ⟨v, hs, hd⟩ := H
    obtain ⟨k, _, hk⟩ := Finset.exists_min_image (Finset.univ : Finset ι)
      (fun i => a i + (v i : ℝ)) Finset.univ_nonempty
    refine ⟨v, a k + (v k : ℝ) + 1/2, hs, fun i => abs_le.mpr ⟨?_, ?_⟩⟩
    · linarith [hk i (Finset.mem_univ i)]
    · linarith [hd i k]
  by_cases h : (∑ i, u i) ≤ K
  · obtain ⟨v, hs, hd⟩ := raise_many a u hu (K - ∑ i, u i).toNat
    exact ⟨v, by omega, hd⟩
  · let b (i : ι) := -a i
    let z (i : ι) := -u i
    have hz (i j : ι) : b i + (z i : ℝ) ≤ b j + (z j : ℝ) + 1 := by
      simp only [b, z, Int.cast_neg]
      linarith [hu j i]
    obtain ⟨w, hw, hd⟩ := raise_many b z hz ((∑ i, u i) - K).toNat
    simp only [z, Finset.sum_neg_distrib] at hw
    refine ⟨fun i => -w i, ?_, ?_⟩
    · rw [Finset.sum_neg_distrib]
      omega
    · intro i j
      have hij := hd j i
      simp only [b, Int.cast_neg] at hij ⊢
      linarith

namespace Dictionary

noncomputable def weight {ι : Type*} (s : Finset ι) : ℝ := (2 : ℝ)⁻¹ ^ s.card

private noncomputable def term {ι : Type*} (z : ι) (s : Finset ι) : Cube ι → ℝ :=
  packTerm s (fun _ => true) z

noncomputable def raw {ι κ : Type*} [Fintype κ] (z : ι)
    (s : κ → Finset ι) (c : κ → ℤ) (x : Cube ι) : ℝ :=
  sign (x z) - 2 * ∑ a, (c a : ℝ) * term z (s a) x

noncomputable def defect {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (s : κ → Finset ι) (c : κ → ℤ) : ℝ :=
  (∑ a, (c a : ℝ) * ∑ b, (c b : ℝ) * weight (s b ∪ s a)) -
    ∑ a, (c a : ℝ) * weight (s a)

noncomputable def single {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (z : ι) (s : κ → Finset ι) (c : κ → ℤ) (i : ι) : ℝ :=
  (if z = i then 1 else 0) - 2 * ∑ a, (c a : ℝ) *
    (weight (s a) * (if i = z then 1 else if i ∈ s a then -1 else 0))

private theorem raw_odd {ι κ : Type*} [Fintype κ] (z : ι)
    (s : κ → Finset ι) (c : κ → ℤ) (x : Cube ι) :
    ∃ k : ℤ, raw z s c x = 2 * (k : ℝ) + 1 := by
  classical
  let k : ℤ := ∑ a, if packHit (s a) (fun _ => true) z x then c a else 0
  have H : (∑ a, (c a : ℝ) * term z (s a) x) = (k : ℝ) * sign (x z) := by
    simp only [k, Int.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : packHit (s a) (fun _ => true) z x <;> simp [term, packTerm, ha]
  unfold raw
  rw [H]
  cases hx : x z
  · exact ⟨-k, by simp [sign] <;> ring⟩
  · exact ⟨k-1, by simp [sign] <;> ring⟩

private theorem moment {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι) (s : Finset ι) (hz : z ∉ s) :
    average (fun x => term z s x * sign (x z)) = weight s := by
  have H := pack_term_singleton z s hz (fun _ => true) z
  rw [coeffAvg (inferInstance : Fintype (Cube ι))] at H
  simpa [term, character, weight] using H

private theorem product_term {ι : Type*} [DecidableEq ι] (z : ι)
    (s t : Finset ι) (x : Cube ι) :
    term z s x * term z t x = term z (s ∪ t) x * sign (x z) := by
  classical
  let m : Cube ι := fun _ => true
  have hu : packHit (s ∪ t) m z x ↔ packHit s m z x ∧ packHit t m z x := by
    constructor
    · intro h
      exact ⟨fun i hi => h i (Finset.mem_union_left _ hi),
             fun i hi => h i (Finset.mem_union_right _ hi)⟩
    · rintro ⟨ha, hb⟩ i hi
      rcases Finset.mem_union.mp hi with h | h
      · exact ha i h
      · exact hb i h
  change packTerm s m z x * packTerm t m z x = packTerm (s ∪ t) m z x * _
  by_cases hs : packHit s m z x <;> by_cases ht : packHit t m z x <;>
    simp [packTerm, hu, hs, ht]

private theorem raw_energy {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (z : ι) (s : κ → Finset ι) (hz : ∀ a, z ∉ s a) (c : κ → ℤ) :
    average (fun x => raw z s c x * raw z s c x) = 1 + 4 * defect s c := by
  classical
  let B (x : Cube ι) := ∑ a, (c a : ℝ) * term z (s a) x
  have inner (h : Cube ι → ℝ) :
      average (fun x => B x * h x) =
        ∑ a, (c a : ℝ) * average (fun x => term z (s a) x * h x) := by
    calc
      _ = average (fun x => ∑ a, (c a : ℝ) * (term z (s a) x * h x)) := by
        apply congrArg average
        funext x
        simp only [B, Finset.sum_mul, mul_assoc]
      _ = _ := by
        rw [cut_avg_sum Finset.univ (fun a x => (c a : ℝ) * (term z (s a) x * h x))]
        exact Finset.sum_congr rfl fun _ _ => cut_avg_scale _ _
  have one : average (fun x => B x * sign (x z)) = ∑ a, (c a : ℝ) * weight (s a) := by
    rw [inner]
    exact Finset.sum_congr rfl fun a _ => congrArg ((c a : ℝ) * ·) (moment z _ (hz a))
  have pair (a b : κ) :
      average (fun x => term z (s b) x * term z (s a) x) = weight (s b ∪ s a) := by
    simp_rw [product_term]
    exact moment z _ (by simp [hz])
  have two : average (fun x => B x * B x) =
      ∑ a, (c a : ℝ) * ∑ b, (c b : ℝ) * weight (s b ∪ s a) := by
    rw [inner B]
    apply Finset.sum_congr rfl
    intro a _
    apply congrArg ((c a : ℝ) * ·)
    rw [show (fun x => term z (s a) x * B x) = (fun x => B x * term z (s a) x)
      from funext (fun x => mul_comm _ _), inner]
    simp_rw [pair]
  have pt (x : Cube ι) : raw z s c x * raw z s c x =
      1 - 2 * (2 * (B x * sign (x z))) + 4 * (B x * B x) := by
    change (sign (x z) - 2 * B x) * (sign (x z) - 2 * B x) = _
    nlinarith only [pack_sign_sq (x z)]
  simp_rw [pt]
  rw [cut_avg_combo (fun x => 2 * (B x * sign (x z))) (fun x => 4 * (B x * B x)),
    cut_avg_scale 2 (fun x => B x * sign (x z)), cut_avg_scale 4 (fun x => B x * B x),
    one, two]
  unfold defect
  ring

private theorem raw_coeff {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (z : ι) (s : κ → Finset ι) (c : κ → ℤ) (S : Finset ι) :
    fourierCoeff (raw z s c) S = (if ({z} : Finset ι) = S then 1 else 0) -
      2 * ∑ a, (c a : ℝ) * fourierCoeff (term z (s a)) S := by
  classical
  have sub (f g : Cube ι → ℝ) :
      fourierCoeff (fun x => f x - g x) S = fourierCoeff f S - fourierCoeff g S := by
    simp only [coeffAvg (inferInstance : Fintype (Cube ι)), average, sub_mul,
      Finset.sum_sub_distrib, mul_sub]
  have hid : (fun x : Cube ι => sign (x z)) = character {z} := by
    funext x; simp [character]
  unfold raw
  rw [sub, hid, pack_coeff_ch, pack_coeff_scale, pack_coeff_sum]
  simp only [pack_coeff_scale]

private theorem raw_single {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (z : ι) (s : κ → Finset ι) (hz : ∀ a, z ∉ s a) (c : κ → ℤ) (i : ι) :
    fourierCoeff (raw z s c) {i} = single z s c i := by
  have h (a : κ) : fourierCoeff (term z (s a)) {i} =
      weight (s a) * (if i = z then 1 else if i ∈ s a then -1 else 0) := by
    simpa [term, weight, sign] using pack_term_singleton z (s a) (hz a) (fun _ => true) i
  simp [raw_coeff, single, h]

/-- Search only the integer coefficients on a dictionary of supports. All
singleton repairs are tested by one rounded vector and a quadratic form
computed from the pairwise union sizes; no cube sum occurs in the test. -/
theorem dictionary_completion {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (z : ι) (s : κ → Finset ι) (hz : ∀ a, z ∉ s a) (c : κ → ℤ)
    (v : ι → ℤ) (hv : ∑ i, v i = 0) (m : ℝ)
    (hnear : ∀ i, |single z s c i + (v i : ℝ) - m| ≤ 1/2) :
    (∃ w : ι → ℤ, (∑ i, w i) = 0 ∧ IsBoolean (patch (raw z s c) w)) ↔
      4 * defect s c +
        ∑ i, ((single z s c i + (v i : ℝ))^2 - (single z s c i)^2) ≤ 0 := by
  have near' (i : ι) : |fourierCoeff (raw z s c) {i} + (v i : ℝ) - m| ≤ 1/2 := by
    rw [raw_single z s hz]; exact hnear i
  obtain ⟨opt, test, _, _⟩ := optimal_singleton_completion (raw z s c) (raw_odd z s c)
    v hv m near'
  rw [opt, test, raw_energy z s hz]
  simp_rw [raw_single z s hz]
  constructor <;> intro H <;> linarith only [H]

/-- An arithmetic certificate at the first viable odd degree. The constructed
gate is explicit: `patch (raw z s c) v`. -/
theorem repaired_septic {n : ℕ} {κ : Type*} [Fintype κ]
    (z : Fin n) (s : κ → Finset (Fin n)) (hz : ∀ a, z ∉ s a)
    (hw : ∀ a, (s a).card ≤ 7) (c : κ → ℤ) (v : Fin n → ℤ)
    (hv : ∑ i, v i = 0)
    (test : 4 * defect s c +
      ∑ i, ((single z s c i + (v i : ℝ))^2 - (single z s c i)^2) ≤ 0)
    (score : 85 / 32 ≤ ∑ i, single z s c i) :
    ∃ f : Cube (Fin n) → ℝ, IsBoolean f ∧ average f = 0 ∧
      fourierDegree f ≤ 7 ∧ Real.sqrt (fourierDegree f) < singletonSum f := by
  classical
  let g := raw z s c
  let f := patch g v
  have hsingle (i : Fin n) : fourierCoeff g {i} = single z s c i := raw_single z s hz c i
  have hb : IsBoolean f := by
    apply (odd_energy f (odd_patch g (raw_odd z s c) v hv)).mpr
    change average (fun x => patch g v x * patch g v x) ≤ 1
    rw [patch_energy, show average (fun x => g x * g x) = 1 + 4 * defect s c
      from raw_energy z s hz c]
    simp_rw [hsingle]
    linarith only [test]
  have ns (S : Finset (Fin n)) (hc : S.card ≠ 1) :
      fourierCoeff f S = fourierCoeff g S := by
    have hn (i : Fin n) : ({i} : Finset (Fin n)) ≠ S := by
      rintro rfl; exact hc (Finset.card_singleton _)
    simp [f, coeff_patch, hn]
  have h0 (a : κ) : fourierCoeff (term z (s a)) ∅ = 0 := by
    rw [term, pack_coeff_at z _ (hz a)]
    simp [packLift]
  have mean : average f = 0 := by
    have H : fourierCoeff f ∅ = 0 := by
      rw [ns ∅ (by simp)]
      simp [g, raw_coeff, h0]
    rw [coeffAvg (inferInstance : Fintype (Cube (Fin n)))] at H
    simpa [character] using H
  have degree : fourierDegree f ≤ 7 := by
    apply Finset.sup_le
    intro S hm
    by_contra! hbig
    have hne : ({z} : Finset (Fin n)) ≠ S := by rintro rfl; simp at hbig
    have zero (a : κ) : fourierCoeff (term z (s a)) S = 0 := by
      rw [term, pack_coeff_at z _ (hz a)]
      apply if_neg
      rintro ⟨sub, eq⟩
      have card := (Finset.card_le_card sub).trans (hw a)
      by_cases he : Even (S.erase z).card
      · rw [packLift, if_pos he] at eq
        have h := congrArg Finset.card eq
        rw [Finset.card_insert_of_notMem (Finset.notMem_erase z S)] at h
        obtain ⟨k, hk⟩ := he
        omega
      · rw [packLift, if_neg he] at eq
        have h := congrArg Finset.card eq
        omega
    exact (Finset.mem_filter.mp hm).2 (by
      rw [ns S (by omega)]
      simp [g, raw_coeff, hne, zero])
  have vr : (∑ i, (v i : ℝ)) = 0 := by exact_mod_cast hv
  have L : singletonSum f = ∑ i, single z s c i := by
    simp [singletonSum, f, coeff_patch, hsingle, Finset.sum_add_distrib, vr]
  have hd : (fourierDegree f : ℝ) ≤ 7 := by exact_mod_cast degree
  have hs := Real.sq_sqrt (Nat.cast_nonneg (fourierDegree f) : (0 : ℝ) ≤ fourierDegree f)
  have strict : Real.sqrt (fourierDegree f) < 85 / 32 := by
    by_contra! h
    have hh := mul_self_le_mul_self (show (0 : ℝ) ≤ 85/32 by norm_num) h
    nlinarith only [hd, hs, hh]
  exact ⟨f, hb, mean, degree, L ▸ strict.trans_le score⟩

end Dictionary
end SingletonRepair
```
