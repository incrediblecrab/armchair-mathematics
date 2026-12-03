import Mathlib

namespace Problem

abbrev Cube (n : ℕ) := Fin n → Bool

def cubeCoord {n : ℕ} (x : Cube n) (i : Fin n) : ℝ :=
  if x i then 1 else -1

def flipAt {n : ℕ} (i : Fin n) (x : Cube n) : Cube n :=
  Function.update x i (!(x i))

noncomputable def thresholdSign (t : ℝ) : ℝ :=
  if 0 ≤ t then 1 else -1

noncomputable def sensitiveVertices {n : ℕ} (f : Cube n → ℝ) (i : Fin n) :
    Finset (Cube n) := by
  classical
  exact Finset.univ.filter fun x => f x ≠ f (flipAt i x)

noncomputable def averageSensitivity {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  ∑ i : Fin n, ((sensitiveVertices f i).card : ℝ) / (2 : ℝ) ^ n

def IsMultilinear {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ m ∈ p.support, ∀ i : Fin n, m i ≤ 1

noncomputable def polynomialValue {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x : Cube n) : ℝ :=
  MvPolynomial.eval (cubeCoord x) p

noncomputable def polynomialThreshold {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Cube n → ℝ :=
  fun x => thresholdSign (polynomialValue p x)

def P : Prop :=
  ∃ C : ℝ, ∀ (n d : ℕ), 1 ≤ n → 1 ≤ d → d ≤ n →
    ∀ p : MvPolynomial (Fin n) ℝ,
      IsMultilinear p → p.totalDegree ≤ d →
        averageSensitivity (polynomialThreshold p) ≤ C * (d : ℝ) * Real.sqrt (n : ℝ)


open scoped BigOperators
noncomputable section

def bucketMean {α : Type*} [Fintype α] (u : α → ℝ) : ℝ :=
  (∑ a, u a) / (Fintype.card α : ℝ)

theorem bucketMean_sum {α β : Type*} [Fintype α] [Fintype β] (u : α → β → ℝ) :
    bucketMean (fun a => ∑ b, u a b) = ∑ b, bucketMean (fun a => u a b) := by
  simp only [bucketMean, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]

theorem bucketMean_comm {α β : Type*} [Fintype α] [Fintype β] (u : α → β → ℝ) :
    bucketMean (fun a => bucketMean (u a)) =
      bucketMean (fun b => bucketMean (fun a => u a b)) := by
  simp only [bucketMean, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  ring

theorem bucketMean_const {α : Type*} [Fintype α] [Nonempty α] (r : ℝ) :
    bucketMean (fun _ : α => r) = r := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [bucketMean, nsmul_eq_mul, mul_comm, hc]

theorem bucketMean_equiv {α : Type*} [Fintype α] (e : α ≃ α) (u : α → ℝ) :
    bucketMean (fun a => u (e a)) = bucketMean u := by
  unfold bucketMean
  rw [Equiv.sum_comp]

theorem bucketMean_mono {α : Type*} [Fintype α] {u v : α → ℝ} (H : ∀ a, u a ≤ v a) :
    bucketMean u ≤ bucketMean v :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => H a) (Nat.cast_nonneg _)

theorem bucketMean_le_const {α : Type*} [Fintype α] [Nonempty α] {u : α → ℝ} {r : ℝ}
    (H : ∀ a, u a ≤ r) : bucketMean u ≤ r :=
  (bucketMean_mono H).trans_eq (bucketMean_const r)

theorem bucketMean_mul_left {α : Type*} [Fintype α] (r : ℝ) (u : α → ℝ) :
    bucketMean (fun a => r * u a) = r * bucketMean u := by
  unfold bucketMean
  rw [← Finset.mul_sum]
  ring

def bucketCut (r s : ℝ) : ℝ := if r ≠ s then 1 else 0

theorem bucket_sensitivity {n : ℕ} (f : Cube n → ℝ) :
    averageSensitivity f =
      ∑ i, bucketMean (fun x => bucketCut (f x) (f (flipAt i x))) := by
  classical
  unfold averageSensitivity
  apply Finset.sum_congr rfl
  intro i _
  have he : (∑ x : Cube n, bucketCut (f x) (f (flipAt i x))) =
      ((sensitiveVertices f i).card : ℝ) := by
    unfold bucketCut sensitiveVertices
    rw [← Finset.sum_filter]
    simp
  unfold bucketMean
  rw [he]
  simp [Cube]

def bucketVertex {n m : ℕ} (h : Fin n → Fin m) (y : Cube m) (a : Cube n) : Cube n :=
  fun i => if y (h i) then !(a i) else a i

def bucketFlip {n m : ℕ} (h : Fin n → Fin m) (j : Fin m) (x : Cube n) : Cube n :=
  fun i => if h i = j then !(x i) else x i

theorem bucketVertex_flip {n m : ℕ} (h : Fin n → Fin m) (y : Cube m) (a : Cube n)
    (j : Fin m) :
    bucketVertex h (flipAt j y) a = bucketFlip h j (bucketVertex h y a) := by
  funext i
  by_cases hi : h i = j
  · cases hy : y j <;> simp [bucketVertex, bucketFlip, flipAt, hi, hy]
  · simp [bucketVertex, bucketFlip, flipAt, hi]

def bucketVertexEquiv {n m : ℕ} (h : Fin n → Fin m) (y : Cube m) : Cube n ≃ Cube n :=
  have hinv : Function.Involutive (bucketVertex h y) := by
    intro a
    funext i
    cases hy : y (h i) <;> simp [bucketVertex, hy]
  ⟨bucketVertex h y, bucketVertex h y, hinv, hinv⟩

def bucketNS {n : ℕ} (m : ℕ) (f : Cube n → ℝ) : ℝ :=
  bucketMean fun j : Fin m => bucketMean fun h : Fin n → Fin m =>
    bucketMean fun x => bucketCut (f x) (f (bucketFlip h j x))

theorem bucket_fixed_hash {n m : ℕ} (h : Fin n → Fin m) (f : Cube n → ℝ) :
    bucketMean (fun a => averageSensitivity (fun y => f (bucketVertex h y a))) =
      ∑ j : Fin m, bucketMean (fun x => bucketCut (f x) (f (bucketFlip h j x))) := by
  simp_rw [bucket_sensitivity]
  rw [bucketMean_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [bucketMean_comm]
  simp_rw [bucketVertex_flip]
  let u := fun x => bucketCut (f x) (f (bucketFlip h j x))
  calc
    _ = bucketMean (fun _ : Cube m => bucketMean u) := by
      apply congrArg bucketMean
      funext y
      exact bucketMean_equiv (bucketVertexEquiv h y) u
    _ = _ := bucketMean_const _

theorem bucket_identity {n m : ℕ} (hm : 0 < m) (f : Cube n → ℝ) :
    bucketMean (fun h : Fin n → Fin m => bucketMean (fun a =>
      averageSensitivity (fun y => f (bucketVertex h y a)))) = m * bucketNS m f := by
  simp_rw [bucket_fixed_hash]
  rw [bucketMean_sum]
  unfold bucketNS
  conv_rhs => rw [bucketMean]
  rw [Fintype.card_fin]
  have hz : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

theorem bucket_coord {n m : ℕ} (h : Fin n → Fin m) (y : Cube m) (a : Cube n)
    (i : Fin n) :
    cubeCoord (bucketVertex h y a) i = (-cubeCoord a i) * cubeCoord y (h i) := by
  cases ha : a i <;> cases hy : y (h i) <;> norm_num [bucketVertex, cubeCoord, ha, hy]

def bucketRed {m : ℕ} (t : Fin m →₀ ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => t j % 2

theorem bucketRed_apply {m : ℕ} (t : Fin m →₀ ℕ) (j : Fin m) :
    bucketRed t j = t j % 2 := rfl

theorem bucket_pow {m : ℕ} (y : Cube m) (j : Fin m) (k : ℕ) :
    cubeCoord y j ^ (k % 2) = cubeCoord y j ^ k := by
  have hs : cubeCoord y j ^ 2 = 1 := by cases hy : y j <;> norm_num [cubeCoord, hy]
  calc
    _ = cubeCoord y j ^ (k % 2) * (cubeCoord y j ^ 2) ^ (k / 2) := by simp [hs]
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

theorem bucketRed_prod {m : ℕ} (t : Fin m →₀ ℕ) (y : Cube m) :
    (bucketRed t).prod (fun j k => cubeCoord y j ^ k) =
      t.prod (fun j k => cubeCoord y j ^ k) := by
  classical
  simp [Finsupp.prod_fintype, bucketRed_apply, bucket_pow]

def bucketTerm {n m : ℕ} (h : Fin n → Fin m) (a : Cube n) (s : Fin n →₀ ℕ) (c : ℝ) :
    MvPolynomial (Fin m) ℝ :=
  MvPolynomial.monomial (bucketRed (s.mapDomain h))
    (c * s.prod (fun i e => (-cubeCoord a i) ^ e))

theorem bucketTerm_eval {n m : ℕ} (h : Fin n → Fin m) (a : Cube n) (s : Fin n →₀ ℕ)
    (c : ℝ) (y : Cube m) :
    MvPolynomial.eval (cubeCoord y) (bucketTerm h a s c) =
      MvPolynomial.eval (cubeCoord (bucketVertex h y a)) (MvPolynomial.monomial s c) := by
  have he : (s.mapDomain h).prod (fun j e => cubeCoord y j ^ e) =
      s.prod (fun i e => cubeCoord y (h i) ^ e) :=
    Finsupp.prod_mapDomain_index (by simp) (by intros; apply pow_add)
  simp only [bucketTerm, MvPolynomial.eval_monomial]
  rw [bucketRed_prod, he]
  simp only [bucket_coord, mul_pow, Finsupp.prod, Finset.prod_mul_distrib, mul_assoc]

def bucketPoly {n m : ℕ} (h : Fin n → Fin m) (a : Cube n) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin m) ℝ :=
  ∑ s ∈ p.support, bucketTerm h a s (MvPolynomial.coeff s p)

theorem bucketPoly_eval {n m : ℕ} (h : Fin n → Fin m) (a : Cube n)
    (p : MvPolynomial (Fin n) ℝ) (y : Cube m) :
    MvPolynomial.eval (cubeCoord y) (bucketPoly h a p) =
      MvPolynomial.eval (cubeCoord (bucketVertex h y a)) p := by
  unfold bucketPoly
  rw [map_sum]
  simp_rw [bucketTerm_eval]
  rw [← map_sum, ← p.as_sum]

theorem bucketPoly_support {n m : ℕ} (h : Fin n → Fin m) (a : Cube n)
    (p : MvPolynomial (Fin n) ℝ) {t : Fin m →₀ ℕ} (ht : t ∈ (bucketPoly h a p).support) :
    ∃ s ∈ p.support, t = bucketRed (s.mapDomain h) := by
  classical
  obtain ⟨s, hs, hts⟩ := Finset.mem_biUnion.mp
    (MvPolynomial.support_sum (s := p.support)
      (f := fun s => bucketTerm h a s (MvPolynomial.coeff s p)) ht)
  change t ∈ (MvPolynomial.monomial (bucketRed (s.mapDomain h))
    (MvPolynomial.coeff s p * s.prod (fun i e => (-cubeCoord a i) ^ e))).support at hts
  exact ⟨s, hs, Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hts)⟩

theorem bucketPoly_multilinear {n m : ℕ} (h : Fin n → Fin m) (a : Cube n)
    (p : MvPolynomial (Fin n) ℝ) : IsMultilinear (bucketPoly h a p) := by
  intro t ht j
  obtain ⟨s, _, rfl⟩ := bucketPoly_support h a p ht
  rw [bucketRed_apply]
  omega

theorem bucketPoly_degree {n m : ℕ} (h : Fin n → Fin m) (a : Cube n)
    (p : MvPolynomial (Fin n) ℝ) :
    (bucketPoly h a p).totalDegree ≤ min p.totalDegree m := by
  classical
  apply Finset.sup_le
  intro t ht
  obtain ⟨s, hs, rfl⟩ := bucketPoly_support h a p ht
  have hdeg : s.sum (fun _ e => e) ≤ p.totalDegree :=
    Finset.le_sup (f := fun v : Fin n →₀ ℕ => v.sum (fun _ e => e)) hs
  have he : (s.mapDomain h).sum (fun _ e => e) = s.sum (fun _ e => e) :=
    Finsupp.sum_mapDomain_index (by simp) (by simp)
  have hred : (bucketRed (s.mapDomain h)).sum (fun _ e => e) =
      ∑ j : Fin m, (s.mapDomain h) j % 2 := by simp [Finsupp.sum_fintype, bucketRed_apply]
  apply le_min
  · refine le_trans ?_ (he.le.trans hdeg)
    rw [hred]
    calc
      _ ≤ ∑ j : Fin m, (s.mapDomain h) j := Finset.sum_le_sum fun j _ => Nat.mod_le _ _
      _ = _ := by simp [Finsupp.sum_fintype]
  · rw [hred]
    calc
      _ ≤ ∑ _j : Fin m, 1 := Finset.sum_le_sum fun j _ => by omega
      _ = m := by simp

theorem bucketPoly_threshold {n m : ℕ} (h : Fin n → Fin m) (a : Cube n)
    (p : MvPolynomial (Fin n) ℝ) :
    polynomialThreshold (bucketPoly h a p) =
      fun y => polynomialThreshold p (bucketVertex h y a) := by
  funext y
  simp [polynomialThreshold, polynomialValue, bucketPoly_eval]

def BucketBound : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (n d m : ℕ), 1 ≤ n → 1 ≤ d → d ≤ n → 0 < m →
    ∀ p : MvPolynomial (Fin n) ℝ, IsMultilinear p → p.totalDegree ≤ d →
      bucketNS m (polynomialThreshold p) ≤ K * (d : ℝ) / Real.sqrt (m : ℝ)

theorem bucket_forward (H : P) : BucketBound := by
  obtain ⟨C, hC⟩ := H
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro n d m _ hd _ hm p _ hp
  let : NeZero m := ⟨hm.ne'⟩
  have hloc (h : Fin n → Fin m) (a : Cube n) :
      averageSensitivity (fun y => polynomialThreshold p (bucketVertex h y a)) ≤
        max C 0 * (d : ℝ) * Real.sqrt (m : ℝ) := by
    rw [← bucketPoly_threshold]
    calc
      _ ≤ C * ((min d m : ℕ) : ℝ) * Real.sqrt (m : ℝ) :=
        hC m (min d m) hm (le_min hd hm) (min_le_right _ _) _
          (bucketPoly_multilinear h a p) ((bucketPoly_degree h a p).trans (min_le_min hp le_rfl))
      _ ≤ max C 0 * ((min d m : ℕ) : ℝ) * Real.sqrt (m : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_left d m) (le_max_right _ _))
        (Real.sqrt_nonneg _)
  have havg := bucketMean_le_const (fun h => bucketMean_le_const (hloc h))
  rw [bucket_identity hm] at havg
  have hspos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
  apply (le_div_iff₀ hspos).2
  have he : (bucketNS m (polynomialThreshold p) * Real.sqrt (m : ℝ)) * Real.sqrt (m : ℝ) =
      (m : ℝ) * bucketNS m (polynomialThreshold p) := by
    rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _), mul_comm]
  by_contra! hb
  have hh := mul_lt_mul_of_pos_right hb hspos
  rw [he] at hh
  exact (not_lt_of_ge havg) hh

def bucketOnly {n m : ℕ} (i : Fin n) (j : Fin m) : Finset (Fin n → Fin m) :=
  Fintype.piFinset fun k => if k = i then {j} else Finset.univ.erase j

theorem bucketOnly_iff {n m : ℕ} {i : Fin n} {j : Fin m} {h : Fin n → Fin m} :
    h ∈ bucketOnly i j ↔ ∀ k, h k = j ↔ k = i := by
  rw [bucketOnly, Fintype.mem_piFinset]
  constructor <;> intro H k <;> specialize H k <;> by_cases hk : k = i <;> simpa [hk] using H

theorem bucketOnly_card {n m : ℕ} (i : Fin n) (j : Fin m) :
    (bucketOnly i j).card = (m - 1) ^ (n - 1) := by
  rw [bucketOnly, Fintype.card_piFinset, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  calc
    _ = ∏ k ∈ Finset.univ.erase i, (if k = i then {j} else Finset.univ.erase j).card := by simp
    _ = ∏ _k ∈ Finset.univ.erase i, (m - 1) := by
      apply Finset.prod_congr rfl
      intro k hk
      simp [(Finset.mem_erase.mp hk).1, Finset.card_erase_of_mem]
    _ = _ := by simp

theorem bucket_single_cut {n m : ℕ} (f : Cube n → ℝ) (j : Fin m) (h : Fin n → Fin m)
    (x : Cube n) :
    (∑ i : Fin n, if h ∈ bucketOnly i j then bucketCut (f x) (f (flipAt i x)) else 0) ≤
      bucketCut (f x) (f (bucketFlip h j x)) := by
  classical
  by_cases hx : ∃ i, h ∈ bucketOnly i j
  · obtain ⟨i, hi⟩ := hx
    have H := bucketOnly_iff.mp hi
    have he : bucketFlip h j x = flipAt i x := by
      funext k
      by_cases hk : k = i
      · subst k
        simp [bucketFlip, (H i).2 rfl, flipAt]
      · simp [bucketFlip, flipAt, H k, hk]
    have hz (k : Fin n) (_ : k ∈ Finset.univ) (hki : k ≠ i) : h ∉ bucketOnly k j :=
      fun hk => hki ((H k).mp ((bucketOnly_iff.mp hk k).mpr rfl))
    rw [Finset.sum_eq_single i (fun k hk hki => if_neg (hz k hk hki)) (by simp), if_pos hi, he]
  · have H : ∀ i, h ∉ bucketOnly i j := fun i hi => hx ⟨i, hi⟩
    simp [H, bucketCut]
    split <;> norm_num

def bucketSingletonMass (n m : ℕ) : ℝ :=
  ((m - 1 : ℕ) : ℝ) ^ (n - 1) / (m : ℝ) ^ n

theorem bucketMean_gate {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) (r : ℝ) :
    bucketMean (fun h => if h ∈ s then r else 0) = ((s.card : ℝ) / Fintype.card α) * r := by
  classical
  unfold bucketMean
  rw [← Finset.sum_filter]
  simp [nsmul_eq_mul]
  ring

theorem bucketMean_single {n m : ℕ} (i : Fin n) (j : Fin m) (r : ℝ) :
    bucketMean (fun h => if h ∈ bucketOnly i j then r else 0) = bucketSingletonMass n m * r := by
  rw [bucketMean_gate, bucketOnly_card]
  simp [bucketSingletonMass]

theorem bucket_single_lower {n m : ℕ} (hm : 0 < m) (f : Cube n → ℝ) :
    bucketSingletonMass n m * averageSensitivity f ≤ bucketNS m f := by
  let : NeZero m := ⟨hm.ne'⟩
  have hloc (j : Fin m) (x : Cube n) :
      (∑ i : Fin n, bucketSingletonMass n m * bucketCut (f x) (f (flipAt i x))) ≤
        bucketMean (fun h => bucketCut (f x) (f (bucketFlip h j x))) := by
    have H := bucketMean_mono (fun h => bucket_single_cut f j h x)
    simpa only [bucketMean_sum, bucketMean_single] using H
  unfold bucketNS
  apply le_trans (le_of_eq (bucketMean_const (α := Fin m) _).symm)
  apply bucketMean_mono
  intro j
  rw [bucketMean_comm]
  have H := bucketMean_mono (hloc j)
  simpa only [bucketMean_sum, bucketMean_mul_left, bucket_sensitivity, Finset.mul_sum] using H

theorem bucket_mass_half (s : ℕ) :
    (1 : ℝ) / 2 ≤ ((2 * (s+1) : ℕ) : ℝ) * bucketSingletonMass (s+1) (2*(s+1)) := by
  let M : ℝ := ((2 * (s+1) : ℕ) : ℝ)
  have hM : 0 < M := by dsimp [M]; positivity
  have hM2 : M = 2 * ((s : ℝ) + 1) := by simp [M]
  have hBase : (-2 : ℝ) ≤ -(1 / M) := by
    have h : 1 / M ≤ 2 := (div_le_iff₀ hM).2 (by rw [hM2]; linarith [Nat.cast_nonneg (α := ℝ) s])
    linarith
  have hs : (s : ℝ) / M ≤ 1/2 := (div_le_iff₀ hM).2 (by rw [hM2]; linarith)
  calc
    (1 : ℝ)/2 ≤ 1 - (s : ℝ)/M := by linarith only [hs]
    _ = 1 + (s : ℝ) * -(1/M) := by ring
    _ ≤ (1 + -(1/M)) ^ s := one_add_mul_le_pow hBase s
    _ = M * bucketSingletonMass (s+1) (2*(s+1)) := by
      have hc : ((2*(s+1) - 1 : ℕ) : ℝ) = M - 1 := by
        simp only [M, Nat.cast_sub (by omega : 1 ≤ 2*(s+1)), Nat.cast_one]
      unfold bucketSingletonMass
      rw [hc]
      change (1 + -(1/M)) ^ s = M * ((M - 1) ^ s / M ^ (s+1))
      have he : 1 + -(1/M) = (M-1)/M := by field_simp; ring
      rw [he, div_pow, pow_succ]
      field_simp [hM.ne'] <;> ring

theorem bucket_reverse_inequality {n : ℕ} (hn : 0 < n) (f : Cube n → ℝ) :
    averageSensitivity f ≤ (2 * ((2*n : ℕ) : ℝ)) * bucketNS (2*n) f := by
  cases n with
  | zero => omega
  | succ s =>
    have H := bucket_single_lower (m := 2*(s+1)) (by omega) f
    have ha : 0 ≤ averageSensitivity f := by unfold averageSensitivity; positivity
    have hh := mul_le_mul_of_nonneg_right (bucket_mass_half s) ha
    have hh' := mul_le_mul_of_nonneg_left H (Nat.cast_nonneg (α := ℝ) (2*(s+1)))
    nlinarith only [hh, hh']

theorem bucket_reverse (H : BucketBound) : P := by
  obtain ⟨K, _, hK⟩ := H
  refine ⟨2 * Real.sqrt 2 * K, ?_⟩
  intro n d hn hd hdn p hp hdeg
  let M : ℝ := ((2*n : ℕ) : ℝ)
  have hM : 0 < M := by dsimp [M]; exact_mod_cast (by omega : 0 < 2*n)
  have hs := Real.sqrt_pos.2 hM
  have hnoise := hK n d (2*n) hn hd hdn (by omega) p hp hdeg
  calc
    _ ≤ (2*M) * bucketNS (2*n) (polynomialThreshold p) := bucket_reverse_inequality hn _
    _ ≤ (2*M) * (K * (d : ℝ) / Real.sqrt M) :=
      mul_le_mul_of_nonneg_left hnoise (by positivity)
    _ = (2 * (K * (d : ℝ))) * ((Real.sqrt M * Real.sqrt M) / Real.sqrt M) := by
      rw [Real.mul_self_sqrt hM.le]
      ring
    _ = (2 * (K * (d : ℝ))) * Real.sqrt M := by field_simp [hs.ne']
    _ = _ := by simp [M, Real.sqrt_mul]; ring

theorem bucket_equivalence : P ↔ BucketBound := ⟨bucket_forward, bucket_reverse⟩

def bucketMask {n m : ℕ} (j : Fin m) (h : Fin n → Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun k => h k = j

def flipMask {n : ℕ} (s : Finset (Fin n)) (x : Cube n) : Cube n :=
  fun k => if k ∈ s then !(x k) else x k

theorem bucketFlip_mask {n m : ℕ} (h : Fin n → Fin m) (j : Fin m) (x : Cube n) :
    bucketFlip h j x = flipMask (bucketMask j h) x := by
  funext k
  simp [bucketFlip, flipMask, bucketMask]

def bucketFiber {n m : ℕ} (s : Finset (Fin n)) (j : Fin m) : Finset (Fin n → Fin m) :=
  Fintype.piFinset fun k => if k ∈ s then {j} else Finset.univ.erase j

theorem bucketFiber_iff {n m : ℕ} {s : Finset (Fin n)} {j : Fin m} {h : Fin n → Fin m} :
    h ∈ bucketFiber s j ↔ bucketMask j h = s := by
  rw [bucketFiber, Fintype.mem_piFinset]
  constructor
  · intro H
    ext k
    specialize H k
    by_cases hk : k ∈ s <;> simpa [bucketMask, hk] using H
  · intro he k
    have H := Finset.ext_iff.mp he k
    by_cases hk : k ∈ s <;> simpa [bucketMask, hk] using H

theorem bucketFiber_card {n m : ℕ} (s : Finset (Fin n)) (j : Fin m) :
    (bucketFiber s j).card = (m - 1) ^ (n - s.card) := by
  rw [bucketFiber, Fintype.card_piFinset]
  calc
    _ = ∏ _k ∈ Finset.univ \ s, (m - 1) := by
      have he : Finset.univ \ s = Finset.univ.filter (fun k => k ∉ s) := by ext; simp
      rw [he, Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro k _
      by_cases hk : k ∈ s <;> simp [hk, Finset.card_erase_of_mem]
    _ = _ := by simp [Finset.card_sdiff_of_subset (Finset.subset_univ s)]

theorem bucket_hash_expect {n m : ℕ} (j : Fin m) (u : Finset (Fin n) → ℝ) :
    bucketMean (fun h => u (bucketMask j h)) =
      ∑ s : Finset (Fin n), (((m-1 : ℕ) : ℝ)^(n-s.card) / (m : ℝ)^n) * u s := by
  classical
  have hex (h : Fin n → Fin m) :
      u (bucketMask j h) = ∑ s : Finset (Fin n), if h ∈ bucketFiber s j then u s else 0 := by
    simp [bucketFiber_iff]
  calc
    _ = bucketMean (fun h => ∑ s : Finset (Fin n), if h ∈ bucketFiber s j then u s else 0) :=
      congrArg bucketMean (funext hex)
    _ = _ := by
      rw [bucketMean_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [bucketMean_gate, bucketFiber_card]
      simp

theorem bucket_weight {n m : ℕ} (hm : 0 < m) (s : Finset (Fin n)) :
    ((m-1 : ℕ) : ℝ)^(n-s.card) / (m : ℝ)^n =
      (1 / (m : ℝ))^s.card * (1 - 1/(m : ℝ))^(n-s.card) := by
  have hcard : s.card ≤ n := by simpa using Finset.card_le_univ s
  have hmn : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hr : 1 - 1/(m : ℝ) = ((m-1 : ℕ) : ℝ)/(m : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    field_simp
  rw [hr, div_pow, div_pow, one_pow, div_mul_div_comm, one_mul, ← pow_add,
    show s.card + (n - s.card) = n by omega]

def bitNoise {n : ℕ} (q : ℝ) (f : Cube n → ℝ) : ℝ :=
  ∑ s : Finset (Fin n), q^s.card * (1-q)^(n-s.card) *
    bucketMean (fun x => bucketCut (f x) (f (flipMask s x)))

theorem bucketNS_eq_noise {n m : ℕ} (hm : 0 < m) (f : Cube n → ℝ) :
    bucketNS m f = bitNoise (1/(m : ℝ)) f := by
  let : NeZero m := ⟨hm.ne'⟩
  unfold bucketNS
  calc
    _ = bucketMean (fun _ : Fin m => bitNoise (1/(m : ℝ)) f) := by
      apply congrArg bucketMean
      funext j
      let u : Finset (Fin n) → ℝ := fun s =>
        bucketMean (fun x => bucketCut (f x) (f (flipMask s x)))
      calc
        _ = bucketMean (fun h => u (bucketMask j h)) := by simp only [u, bucketFlip_mask]
        _ = _ := by
          rw [bucket_hash_expect]
          unfold bitNoise
          apply Finset.sum_congr rfl
          intro s _
          rw [bucket_weight hm]
    _ = _ := bucketMean_const _

theorem bucket_noise_equivalence : P ↔
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n d m : ℕ), 1 ≤ n → 1 ≤ d → d ≤ n → 0 < m →
      ∀ p : MvPolynomial (Fin n) ℝ, IsMultilinear p → p.totalDegree ≤ d →
        bitNoise (1 / (m : ℝ)) (polynomialThreshold p) ≤ K * (d : ℝ) / Real.sqrt (m : ℝ) := by
  rw [bucket_equivalence]
  constructor <;> rintro ⟨K, hK, H⟩ <;> refine ⟨K, hK, ?_⟩ <;>
    intro n d m hn hd hdn hm p hp hdeg <;>
    simpa only [bucketNS_eq_noise hm] using H n d m hn hd hdn hm p hp hdeg

end



end Problem
