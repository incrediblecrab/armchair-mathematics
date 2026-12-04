```lean
namespace SignedBucketSpectrum

noncomputable def mean {A : Type*} [Fintype A] (v : A → ℝ) : ℝ :=
  (∑ a, v a) / (Fintype.card A : ℝ)

def bit (u x : Bool) : ℝ := if u then (if x then 1 else -1) else 1

def character {n : ℕ} (u x : Cube n) : ℝ := ∏ i, bit (u i) (x i)

noncomputable def coeff {n : ℕ} (g : Cube n → ℝ) (u : Cube n) : ℝ :=
  mean fun x => g x * character u x

def level {n : ℕ} (u : Cube n) : ℕ :=
  (Finset.univ.filter fun i => u i = true).card

def signed {n m : ℕ} (b : Fin n → Fin m) (s : Cube n) (z : Cube m) : Cube n :=
  fun i => if z (b i) then !(s i) else s i

private def toggle {n m : ℕ} (j : Fin m) (b : Fin n → Fin m) (x : Cube n) :
    Cube n := fun i => if b i = j then !(x i) else x i

private def splitEquiv (A : Type*) (n : ℕ) :
    (A × (Fin n → A)) ≃ (Fin (n+1) → A) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, fun i => x i.succ)
  left_inv := by rintro ⟨a,x⟩; simp
  right_inv := by
    intro x
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

set_option maxHeartbeats 4000000 in
private theorem factor {A : Type*} [Fintype A] (n : ℕ) (v : Fin n → A → ℝ) :
    (∑ b : Fin n → A, ∏ i, v i (b i)) = ∏ i, ∑ a, v i a := by
  classical
  first
  | exact (Fintype.prod_sum v).symm
  | exact (Finset.prod_univ_sum v).symm
  | induction n with
    | zero => simp
    | succ n ih =>
      let F (b : Fin (n+1) → A) : ℝ := ∏ i, v i (b i)
      have hc (a : A) (b : Fin n → A) :
          F ((splitEquiv A n) (a,b)) = v 0 a * ∏ i : Fin n, v i.succ (b i) := by
        dsimp only [F]
        rw [Fin.prod_univ_succ] <;> simp [splitEquiv]
      calc
        _ = ∑ t : A × (Fin n → A), F ((splitEquiv A n) t) :=
          ((splitEquiv A n).sum_comp F).symm
        _ = ∑ a : A, ∑ b : Fin n → A, F ((splitEquiv A n) (a,b)) := by
          rw [Fintype.sum_prod_type]
        _ = ∑ a : A, v 0 a * (∑ b : Fin n → A, ∏ i, v i.succ (b i)) := by
          simp only [hc, Finset.mul_sum]
        _ = _ := by
          rw [ih (fun i => v i.succ), Fin.prod_univ_succ, Finset.sum_mul]

private theorem meanProduct {A : Type*} [Fintype A] (n : ℕ) (v : Fin n → A → ℝ) :
    mean (fun b : Fin n → A => ∏ i, v i (b i)) = ∏ i, mean (v i) := by
  classical
  unfold mean
  rw [factor]
  simp [Finset.prod_div_distrib]

private theorem meanScale {A : Type*} [Fintype A] (a : ℝ) (f : A → ℝ) :
    mean (fun x => a * f x) = a * mean f := by
  unfold mean
  rw [← Finset.mul_sum]
  ring

private theorem meanSub {A : Type*} [Fintype A] (f h : A → ℝ) :
    mean (fun x => f x - h x) = mean f - mean h := by
  simp only [mean, Finset.sum_sub_distrib, sub_div]

private theorem meanConst {A : Type*} [Fintype A] [Nonempty A] (a : ℝ) :
    mean (fun _ : A => a) = a := by
  have h : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [mean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [h]

private theorem meanSum {A U : Type*} [Fintype A] [Fintype U] (v : U → A → ℝ) :
    mean (fun x => ∑ u, v u x) = ∑ u, mean (v u) := by
  simp only [mean, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_comm

private theorem meanSwap {A B : Type*} [Fintype A] [Fintype B] (v : A → B → ℝ) :
    mean (fun a => mean (v a)) = mean (fun b => mean (fun a => v a b)) := by
  simp only [mean, div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

private theorem meanMono {A : Type*} [Fintype A] (f h : A → ℝ)
    (hh : ∀ a, f a ≤ h a) : mean f ≤ mean h := by
  unfold mean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => hh a) (by positivity)

private theorem kernel {n : ℕ} (x y : Cube n) :
    (∑ u : Cube n, character u x * character u y) =
      if x = y then (2 : ℝ)^n else 0 := by
  classical
  have h (a b : Bool) :
      (∑ c : Bool, bit c a * bit c b) = if a = b then (2 : ℝ) else 0 := by
    cases a <;> cases b <;> norm_num [Fintype.sum_bool, bit]
  unfold character
  simp_rw [← Finset.prod_mul_distrib]
  rw [factor n (fun i c => bit c (x i) * bit c (y i))]
  simp_rw [h]
  by_cases he : x = y
  · subst y
    simp
  · rw [if_neg he]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hn
      exact he (funext hn)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private theorem reconstruct {n : ℕ} (g : Cube n → ℝ) (x : Cube n) :
    (∑ u : Cube n, coeff g u * character u x) = g x := by
  classical
  calc
    _ = (∑ y : Cube n, g y * ∑ u : Cube n, character u y * character u x) /
        (Fintype.card (Cube n) : ℝ) := by
      unfold coeff mean
      simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = _ := by
      simp_rw [kernel]
      have hc : (Fintype.card (Cube n) : ℝ) = (2 : ℝ)^n := by simp [Cube]
      rw [hc]
      simp [mul_ite]

private theorem parseval {n : ℕ} (g : Cube n → ℝ) :
    mean (fun x => (g x)^2) = ∑ u : Cube n, (coeff g u)^2 := by
  calc
    _ = mean (fun x => ∑ u : Cube n, coeff g u * (g x * character u x)) := by
      apply congrArg mean
      funext x
      calc
        (g x)^2 = g x * (∑ u : Cube n, coeff g u * character u x) := by
          rw [reconstruct, pow_two]
        _ = _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro u _
          ring
    _ = _ := by
      rw [meanSum]
      apply Finset.sum_congr rfl
      intro u _
      rw [meanScale]
      change coeff g u * coeff g u = (coeff g u)^2
      ring

private theorem levelPower {n : ℕ} (u : Cube n) (r : ℝ) :
    (∏ i : Fin n, if u i then r else 1) = r ^ level u := by
  classical
  let S := Finset.univ.filter fun i => u i = true
  calc
    _ = ∏ i ∈ S, (if u i then r else 1) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro i _ hi
      have hn : u i ≠ true :=
        fun he => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
      simp [hn]
    _ = ∏ _i ∈ S, r := by
      apply Finset.prod_congr rfl
      intro i hi
      exact if_pos (Finset.mem_filter.mp hi).2
    _ = _ := by simp [S, level]

private theorem eigen {n m : ℕ} (j : Fin m) (u x : Cube n) :
    mean (fun b : Fin n → Fin m => character u (toggle j b x)) =
      character u x * (1 - 2/(m : ℝ)) ^ level u := by
  classical
  have hmN : m ≠ 0 := by have := j.isLt; omega
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast hmN
  have one (s t : Bool) :
      mean (fun a : Fin m => bit s (if a = j then !t else t)) =
        bit s t * (if s then 1 - 2/(m : ℝ) else 1) := by
    have form (a : Fin m) :
        bit s (if a = j then !t else t) =
          bit s t + (if a = j then bit s (!t) - bit s t else 0) := by
      by_cases h : a = j <;> simp [h]
    unfold mean
    simp_rw [form]
    rw [Finset.sum_add_distrib]
    cases s <;> cases t <;>
      simp [bit, nsmul_eq_mul, hm] <;> field_simp [hm] <;> ring
  change mean (fun b : Fin n → Fin m =>
    ∏ i, bit (u i) (if b i = j then !(x i) else x i)) = _
  rw [meanProduct n (fun i a => bit (u i) (if a = j then !(x i) else x i))]
  simp_rw [one]
  rw [Finset.prod_mul_distrib, levelPower]
  rfl

private theorem noiseAt {n m : ℕ} (g : Cube n → ℝ) (j : Fin m) (x : Cube n) :
    mean (fun b : Fin n → Fin m => g (toggle j b x)) =
      ∑ u : Cube n, (coeff g u * character u x) * (1 - 2/(m : ℝ)) ^ level u := by
  calc
    _ = mean (fun b : Fin n → Fin m =>
        ∑ u : Cube n, coeff g u * character u (toggle j b x)) := by
      simp_rw [reconstruct]
    _ = _ := by
      rw [meanSum]
      apply Finset.sum_congr rfl
      intro u _
      rw [meanScale, eigen]
      ring

private theorem edgeAt {n m : ℕ} (g : Cube n → ℝ) (j : Fin m) (x : Cube n) :
    mean (fun b : Fin n → Fin m => g x * (g x - g (toggle j b x))) =
      ∑ u : Cube n, (coeff g u * (1 - (1 - 2/(m : ℝ)) ^ level u)) *
        (g x * character u x) := by
  letI : Nonempty (Fin m) := ⟨j⟩
  calc
    _ = g x * (g x - ∑ u : Cube n,
        (coeff g u * character u x) * (1 - 2/(m : ℝ)) ^ level u) := by
      rw [meanScale, meanSub, meanConst, noiseAt]
    _ = g x * ((∑ u : Cube n, coeff g u * character u x) -
        ∑ u : Cube n, (coeff g u * character u x) * (1 - 2/(m : ℝ)) ^ level u) := by
      rw [reconstruct]
    _ = _ := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      ring

private theorem signedTwice {n m : ℕ} (b : Fin n → Fin m) (s : Cube n) (z : Cube m) :
    signed b (signed b s z) z = s := by
  funext i
  cases h : z (b i) <;> simp [signed, h]

private def shift {n m : ℕ} (b : Fin n → Fin m) (z : Cube m) : Cube n ≃ Cube n where
  toFun s := signed b s z
  invFun s := signed b s z
  left_inv s := signedTwice b s z
  right_inv s := signedTwice b s z

private theorem signedFlip {n m : ℕ} (b : Fin n → Fin m) (s : Cube n)
    (j : Fin m) (z : Cube m) :
    signed b s (flipAt j z) = toggle j b (signed b s z) := by
  funext i
  by_cases h : b i = j
  · cases hz : z j <;> simp [signed, toggle, flipAt, h, hz]
  · simp [signed, toggle, flipAt, h]

theorem signedBucketDirichlet {n m : ℕ} (g : Cube n → ℝ) (j : Fin m) (z : Cube m) :
    mean (fun b : Fin n → Fin m => mean (fun s : Cube n =>
      g (signed b s z) * (g (signed b s z) - g (signed b s (flipAt j z))))) =
    ∑ u : Cube n, (coeff g u)^2 * (1 - (1 - 2/(m : ℝ)) ^ level u) := by
  classical
  have reduce (b : Fin n → Fin m) :
      mean (fun s : Cube n =>
        g (signed b s z) * (g (signed b s z) - g (signed b s (flipAt j z)))) =
      mean (fun x : Cube n => g x * (g x - g (toggle j b x))) := by
    simp only [signedFlip]
    unfold mean
    apply congrArg (fun t : ℝ => t / (Fintype.card (Cube n) : ℝ))
    exact (shift b z).sum_comp (fun x => g x * (g x - g (toggle j b x)))
  calc
    _ = mean (fun x : Cube n => mean (fun b : Fin n → Fin m =>
        g x * (g x - g (toggle j b x)))) := by
      simp_rw [reduce]
      exact meanSwap _
    _ = _ := by
      simp_rw [edgeAt]
      rw [meanSum]
      apply Finset.sum_congr rfl
      intro u _
      rw [meanScale]
      change (_ * _) * coeff g u = _
      ring

noncomputable def pairMean {n m : ℕ} (g : Cube n → ℝ) (j : Fin m) (z : Cube m)
    (F : ℝ → ℝ → ℝ) : ℝ :=
  mean fun b : Fin n → Fin m => mean fun s : Cube n =>
    F (g (signed b s z)) (g (signed b s (flipAt j z)))

private theorem pairFirst {n m : ℕ} (g : Cube n → ℝ) (j : Fin m) (z : Cube m)
    (w : ℝ → ℝ) :
    pairMean g j z (fun a _ => w a) = mean (fun x => w (g x)) := by
  letI : Nonempty (Fin m) := ⟨j⟩
  have h (b : Fin n → Fin m) :
      mean (fun s : Cube n => w (g (signed b s z))) = mean (fun x => w (g x)) := by
    unfold mean
    apply congrArg (fun t : ℝ => t / (Fintype.card (Cube n) : ℝ))
    exact (shift b z).sum_comp (fun x => w (g x))
  unfold pairMean
  simp_rw [h]
  exact meanConst _

/-- After division by twice the incident-stage mass, the cascade edge ratio
captures the stated fraction of the ternary seed's density-normalized Walsh tail.
The cross-multiplied statement also covers the identically zero seed. -/
theorem signedBucketNormalizedTail {n m : ℕ} (hm : 2 ≤ m) (k : ℕ)
    (g : Cube n → ℝ) (hg : ∀ x, g x = -1 ∨ g x = 0 ∨ g x = 1)
    (j : Fin m) (z : Cube m) :
    (1 - (1 - 2/(m : ℝ))^k) *
        (∑ u ∈ Finset.univ.filter (fun u : Cube n => k ≤ level u), (coeff g u)^2) *
        pairMean g j z (fun a b => max (a^2) (b^2)) ≤
      mean (fun x => (g x)^2) * pairMean g j z (fun a b => |a-b|) := by
  classical
  let r : ℝ := 1 - 2/(m : ℝ)
  let S := Finset.univ.filter (fun u : Cube n => k ≤ level u)
  let ρ := mean (fun x => (g x)^2)
  let U := pairMean g j z (fun a b => max (a^2) (b^2))
  let D := pairMean g j z (fun a b => a*(a-b))
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hr0 : 0 ≤ r := sub_nonneg.mpr ((div_le_iff₀ hmpos).mpr (by simpa using hmR))
  have hr1 : r ≤ 1 := sub_le_self _ (by positivity)
  have atten (a b : ℕ) : r^(a+b) ≤ r^a := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.add_succ, pow_succ]
      calc
        r^(a+b) * r ≤ r^(a+b) * 1 := mul_le_mul_of_nonneg_left hr1 (pow_nonneg hr0 _)
        _ ≤ r^a := by simpa using ih
  have decay {a b : ℕ} (hab : a ≤ b) : r^b ≤ r^a := by
    simpa only [show a+(b-a)=b by omega] using atten a (b-a)
  have hD : D = ∑ u : Cube n, (coeff g u)^2 * (1 - r^level u) :=
    signedBucketDirichlet g j z
  have hρ : ρ = ∑ u : Cube n, (coeff g u)^2 := parseval g
  have hDρ : D ≤ ρ := by
    rw [hD, hρ]
    apply Finset.sum_le_sum
    intro u _
    calc
      _ ≤ (coeff g u)^2 * 1 := mul_le_mul_of_nonneg_left
        (sub_le_self _ (pow_nonneg hr0 _)) (sq_nonneg _)
      _ = _ := mul_one _
  have htail : (1-r^k) * (∑ u ∈ S, (coeff g u)^2) ≤ D := by
    rw [hD, Finset.mul_sum]
    calc
      _ ≤ ∑ u ∈ S, (coeff g u)^2 * (1-r^level u) := by
        apply Finset.sum_le_sum
        intro u hu
        have hku : k ≤ level u := (Finset.mem_filter.mp hu).2
        rw [mul_comm (1-r^k)]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left (decay hku) _) (sq_nonneg _)
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        intro u _ _
        have hh : r ^ level u ≤ 1 := by simpa using decay (Nat.zero_le (level u))
        exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hh)
  have hfirst : pairMean g j z (fun a _ => a^2) = ρ := pairFirst g j z (fun a => a^2)
  have hρU : ρ ≤ U := by
    rw [← hfirst]
    dsimp only [U, pairMean]
    apply meanMono
    intro b
    apply meanMono
    intro s
    exact le_max_left _ _
  have hU : 0 ≤ U := by
    apply le_trans _ hρU
    rw [hρ]
    exact Finset.sum_nonneg fun u _ => sq_nonneg _
  have absId (x y : Cube n) :
      |g x - g y| = max ((g x)^2) ((g y)^2) - ((g x)^2 - g x * (g x - g y)) := by
    rcases hg x with hx | hx | hx <;> rcases hg y with hy | hy | hy <;>
      norm_num [hx, hy, max_def]
  have hL : pairMean g j z (fun a b => |a-b|) = U - (ρ-D) := by
    rw [← hfirst]
    dsimp only [U, D, pairMean]
    simp_rw [absId, meanSub]
  change ((1-r^k) * (∑ u ∈ S, (coeff g u)^2)) * U ≤
    ρ * pairMean g j z (fun a b => |a-b|)
  apply le_trans (mul_le_mul_of_nonneg_right htail hU)
  rw [hL]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hDρ) (sub_nonneg.mpr hρU)]

end SignedBucketSpectrum
```
