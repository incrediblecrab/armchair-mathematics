import Mathlib

namespace Problem

abbrev RealL2 := lp (fun _ : ℕ => ℝ) 2

def DoublingAtMost (S : Set RealL2) (bound : ℕ) : Prop :=
  ∀ x : S, ∀ r : ℝ, 0 < r →
    ∃ centers : Finset S, centers.card ≤ bound ∧
      ∀ y : S, dist y x < r → ∃ c ∈ centers, dist y c < r / 2

def IsDoubling (S : Set RealL2) : Prop :=
  ∃ bound : ℕ, DoublingAtMost S bound

def AdmitsBiLipschitzEmbedding (S : Set RealL2) (k : ℕ) : Prop :=
  ∃ f : S → EuclideanSpace ℝ (Fin k),
    ∃ a : ℝ, 0 < a ∧ ∃ D : ℝ, 1 ≤ D ∧
      ∀ x y : S, a * dist x y ≤ dist (f x) (f y) ∧
        dist (f x) (f y) ≤ D * a * dist x y

def P : Prop :=
  ∀ S : Set RealL2, IsDoubling S → ∃ k : ℕ, AdmitsBiLipschitzEmbedding S k


theorem fourTree_cover {S : Set RealL2} {b : ℕ} (h : DoublingAtMost S b)
    (x : S) (m : ℕ) (t : ℝ) (ht : 0 < t) :
    ∃ C : Finset S, C.card ≤ b ^ m ∧
      ∀ y : S, dist y x < (2 : ℝ) ^ m * t → ∃ c ∈ C, dist y c < t := by
  classical
  induction m generalizing x with
  | zero =>
      refine ⟨{x}, by simp, ?_⟩
      intro y hy
      exact ⟨x, by simp, by simpa using hy⟩
  | succ m ih =>
      obtain ⟨C, hC, hcov⟩ := h x ((2 : ℝ) ^ (m + 1) * t) (by positivity)
      choose F hF hFc using ih
      refine ⟨C.biUnion F, ?_, ?_⟩
      · calc
          (C.biUnion F).card ≤ ∑ c ∈ C, (F c).card := Finset.card_biUnion_le
          _ ≤ ∑ _c ∈ C, b ^ m := Finset.sum_le_sum fun c _ => hF c
          _ = C.card * b ^ m := by simp
          _ ≤ b ^ (m + 1) := by
            rw [pow_succ']
            exact Nat.mul_le_mul_right _ hC
      · intro y hy
        obtain ⟨c, hc, hyc⟩ := hcov y hy
        obtain ⟨d, hd, hyd⟩ := hFc c y (by rw [pow_succ] at hyc; linarith)
        exact ⟨d, Finset.mem_biUnion.mpr ⟨c, hc, hd⟩, hyd⟩

theorem fourTree_pack {S : Set RealL2} {b : ℕ} (h : DoublingAtMost S b)
    {ι : Type*} (p : ι → S) (x : S) (m : ℕ) (t : ℝ) (ht : 0 < t)
    (hin : ∀ i, dist (p i) x < (2 : ℝ) ^ m * t)
    (hsep : ∀ i j, dist (p i) (p j) < 2 * t → i = j) :
    ∃ g : ι → Fin (b ^ m), Function.Injective g := by
  classical
  obtain ⟨C, hC, hcov⟩ := fourTree_cover h x m t ht
  choose c hc hd using fun i : ι => hcov (p i) (hin i)
  let g : ι → ↥C := fun i => ⟨c i, hc i⟩
  let e := Fintype.equivFin ↥C
  have hsize : Fintype.card ↥C ≤ b ^ m := by simpa using hC
  refine ⟨fun i => Fin.castLE hsize (e (g i)), ?_⟩
  intro i j hij
  have he : e (g i) = e (g j) := by
    apply Fin.ext
    exact congrArg (fun z : Fin (b ^ m) => z.val) hij
  have heq : c i = c j := congrArg Subtype.val (e.injective he)
  apply hsep i j
  calc
    dist (p i) (p j) ≤ dist (p i) (c i) + dist (c i) (p j) := dist_triangle _ _ _
    _ < 2 * t := by
      have hj : dist (c i) (p j) < t := by rw [heq, dist_comm]; exact hd j
      linarith [hd i]

def fourTreeChain {X : Type*} [PseudoMetricSpace X] (r : ℝ) : Setoid X where
  r x y := ∀ E : Setoid X, (∀ u v : X, dist u v < r → E.r u v) → E.r x y
  iseqv := {
    refl := fun x E _ => E.refl x
    symm := fun h E hE => E.symm (h E hE)
    trans := fun h₁ h₂ E hE => E.trans (h₁ E hE) (h₂ E hE) }

theorem fourTree_labels {S : Set RealL2} {b m : ℕ} (h : DoublingAtMost S b)
    {r A : ℝ} (hr : 0 < r) (hm : 8 * A < (2 : ℝ) ^ m)
    (hdiam : ∀ x y : S, (fourTreeChain (4 * r)).r x y → dist x y ≤ A * (4 * r)) :
    ∃ L : S → Fin (b ^ m),
      (∀ x y, (fourTreeChain r).r x y → L x = L y) ∧
      (∀ x y, (fourTreeChain (4 * r)).r x y → L x = L y → (fourTreeChain r).r x y) := by
  classical
  let R : Setoid S := fourTreeChain r
  let T : Setoid S := fourTreeChain (4 * r)
  have incl {x y : S} (hxy : R.r x y) : T.r x y := by
    intro E hE
    exact hxy E (fun u v huv => hE u v (by linarith))
  let par : Quotient R → Quotient T :=
    Quotient.lift (fun x : S => Quotient.mk T x) (fun _ _ hxy => Quotient.sound (incl hxy))
  have par_out (q : Quotient R) : Quotient.mk T q.out = par q := by
    change par (Quotient.mk R q.out) = par q
    rw [Quotient.out_eq]
  let F (p : Quotient T) := {q : Quotient R // par q = p}
  have localLabel (p : Quotient T) : ∃ f : F p → Fin (b ^ m), Function.Injective f := by
    apply fourTree_pack h (fun i : F p => i.val.out) p.out m (r / 2) (by linarith)
    · intro i
      have he : Quotient.mk T i.val.out = Quotient.mk T p.out :=
        (par_out _).trans (i.property.trans (Quotient.out_eq p).symm)
      have hd := hdiam _ _ (Quotient.exact he : T.r _ _)
      nlinarith [mul_lt_mul_of_pos_right hm hr]
    · intro i j hij
      apply Subtype.ext
      have hr' : dist i.val.out j.val.out < r := by linarith
      have he : R.r i.val.out j.val.out := fun E hE => hE _ _ hr'
      exact (Quotient.out_eq i.val).symm.trans ((Quotient.sound he).trans (Quotient.out_eq j.val))
  choose f hf using localLabel
  let L (q : Quotient R) := f (par q) ⟨q, rfl⟩
  have compat (p : Quotient T) (q : F p) : L q.val = f p q := by
    rcases q with ⟨q, hq⟩
    subst p
    rfl
  refine ⟨fun x => L (Quotient.mk R x), fun _ _ hxy => congrArg L (Quotient.sound hxy), ?_⟩
  intro x y hxy hL
  let i := Quotient.mk R x
  let j := Quotient.mk R y
  have hp : par j = par i := (Quotient.sound (s := T) hxy).symm
  let j' : F (par i) := ⟨j, hp⟩
  have eqf : f (par i) ⟨i, rfl⟩ = f (par i) j' := hL.trans (compat _ j')
  exact Quotient.exact (congrArg Subtype.val (hf _ eqf))

noncomputable def fourTreeTerm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s : ℤ) (d : ℤ → V) (n : ℕ) : V :=
  ((4 : ℝ) ^ s * (1 / 4 : ℝ) ^ n) • d (s - (n : ℤ))

noncomputable def fourTreeSum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s : ℤ) (d : ℤ → V) : V :=
  ∑' n : ℕ, fourTreeTerm s d n

theorem fourTreeMajor (s : ℤ) (B : ℝ) :
    HasSum (fun n : ℕ => ((4 : ℝ) ^ s * B) * (1 / 4 : ℝ) ^ n)
      (((4 : ℝ) ^ s * B) * (4 / 3)) := by
  have hg : HasSum (fun n : ℕ => (1 / 4 : ℝ) ^ n) (1 - 1 / 4 : ℝ)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  rw [show (4 / 3 : ℝ) = (1 - 1 / 4 : ℝ)⁻¹ by norm_num]
  exact hg.mul_left _

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {d e : ℤ → V} {B K : ℝ}

theorem fourTreeDom (hd : ∀ j, ‖d j‖ ≤ B) (s : ℤ) (n : ℕ) :
    ‖fourTreeTerm s d n‖ ≤ ((4 : ℝ) ^ s * B) * (1 / 4 : ℝ) ^ n := by
  rw [fourTreeTerm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ ((4 : ℝ) ^ s * (1 / 4 : ℝ) ^ n) * B :=
      mul_le_mul_of_nonneg_left (hd _) (by positivity)
    _ = _ := by ring

variable [CompleteSpace V]

theorem fourTreeSummable (hd : ∀ j, ‖d j‖ ≤ B) (s : ℤ) :
    Summable (fourTreeTerm s d) :=
  Summable.of_norm_bounded (fourTreeMajor s B).summable (fourTreeDom hd s)

omit [CompleteSpace V] in
theorem fourTreeBound (hd : ∀ j, ‖d j‖ ≤ B) (s : ℤ) :
    ‖fourTreeSum s d‖ ≤ ((4 : ℝ) ^ s * B) * (4 / 3) := by
  have hn : Summable (fun n => ‖fourTreeTerm s d n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fourTreeDom hd s)
      (fourTreeMajor s B).summable
  calc
    _ ≤ ∑' n, ‖fourTreeTerm s d n‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : ℕ, ((4 : ℝ) ^ s * B) * (1 / 4 : ℝ) ^ n :=
      hn.tsum_le_tsum (fourTreeDom hd s) (fourTreeMajor s B).summable
    _ = _ := (fourTreeMajor s B).tsum_eq

theorem fourTreeSub (hd : ∀ j, ‖d j‖ ≤ K) (he : ∀ j, ‖e j‖ ≤ K) (s : ℤ) :
    fourTreeSum s d - fourTreeSum s e = fourTreeSum s (fun j => d j - e j) := by
  unfold fourTreeSum
  rw [← (fourTreeSummable hd s).tsum_sub (fourTreeSummable he s)]
  apply tsum_congr
  intro n
  simp only [fourTreeTerm, smul_sub]

theorem fourTreeRec (hd : ∀ j, ‖d j‖ ≤ B) (s : ℤ) :
    fourTreeSum (s + 1) d = (4 : ℝ) ^ (s + 1) • d (s + 1) + fourTreeSum s d := by
  unfold fourTreeSum
  rw [(fourTreeSummable hd (s + 1)).tsum_eq_zero_add]
  congr 1
  · simp [fourTreeTerm]
  · apply tsum_congr
    intro n
    unfold fourTreeTerm
    rw [Nat.cast_succ, show s + 1 - ((n : ℤ) + 1) = s - n by omega,
      zpow_add₀ (by norm_num : (4 : ℝ) ≠ 0), zpow_one, pow_succ]
    congr 1
    ring

theorem fourTreeStable (hd : ∀ j, ‖d j‖ ≤ B) (s n : ℤ) (hsn : s ≤ n)
    (hz : ∀ j, s < j → d j = 0) : fourTreeSum n d = fourTreeSum s d := by
  apply Int.le_induction (motive := fun j _ => fourTreeSum j d = fourTreeSum s d) ?_ ?_ n hsn
  · rfl
  · intro j hj ih
    rw [fourTreeRec hd, hz _ (by omega), smul_zero, zero_add, ih]

theorem fourTreeLeading (hd : ∀ j, ‖d j‖ ≤ B) (s : ℤ) (h : ‖d s‖ = B) :
    ((4 : ℝ) ^ s * B) * (2 / 3) ≤ ‖fourTreeSum s d‖ := by
  have hi : s - 1 + 1 = s := by omega
  have hrec := fourTreeRec hd (s - 1)
  rw [hi] at hrec
  have hp : (4 : ℝ) ^ s = (4 : ℝ) ^ (s - 1) * 4 := by
    calc
      _ = (4 : ℝ) ^ (s - 1 + 1) := by rw [hi]
      _ = _ := by rw [zpow_add₀ (by norm_num : (4 : ℝ) ≠ 0), zpow_one]
  have hl : ‖(4 : ℝ) ^ s • d s‖ ≤ ‖fourTreeSum s d‖ + ‖fourTreeSum (s - 1) d‖ := by
    calc
      _ = ‖fourTreeSum s d - fourTreeSum (s - 1) d‖ := by rw [hrec, add_sub_cancel_right]
      _ ≤ _ := norm_sub_le _ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), h] at hl
  calc
    _ = (4 : ℝ) ^ s * B - ((4 : ℝ) ^ (s - 1) * B) * (4 / 3) := by rw [hp]; ring
    _ ≤ _ := by linarith [fourTreeBound hd (s - 1)]

end

theorem fourTree_chain_embedding {S : Set RealL2} {b m : ℕ} (h : DoublingAtMost S b)
    {A : ℝ} (hA : 1 ≤ A) (hm : 8 * A < (2 : ℝ) ^ m)
    (hdiam : ∀ r : ℝ, 0 < r → ∀ x y : S, (fourTreeChain r).r x y → dist x y ≤ A * r) :
    ∃ f : S → EuclideanSpace ℝ (Fin (b ^ m)), ∀ x y : S,
      (Real.sqrt 2 / (6 * A)) * dist x y ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ (8 * A) * (Real.sqrt 2 / (6 * A)) * dist x y := by
  classical
  by_cases hn : Nonempty S
  swap
  · exact ⟨fun _ => 0, fun x _ => (hn ⟨x⟩).elim⟩
  have hAp : 0 < A := by linarith
  let o := Classical.choice hn
  let R (j : ℤ) : Setoid S := fourTreeChain ((4 : ℝ) ^ j)
  have hp (j : ℤ) : (4 : ℝ) ^ (j + 1) = 4 * (4 : ℝ) ^ j := by
    rw [zpow_add₀ (by norm_num : (4 : ℝ) ≠ 0), zpow_one, mul_comm]
  have levels (j : ℤ) : ∃ L : S → Fin (b ^ m),
      (∀ x y, (R j).r x y → L x = L y) ∧
      (∀ x y, (R (j + 1)).r x y → L x = L y → (R j).r x y) := by
    obtain ⟨lab, hsame, hchild⟩ :=
      fourTree_labels h (r := (4 : ℝ) ^ j) (by positivity) hm (hdiam _ (by positivity))
    refine ⟨lab, hsame, ?_⟩
    intro x y hparent he
    refine hchild x y ?_ he
    intro E hE
    exact hparent E (fun u v huv => hE u v (lt_of_lt_of_le huv (hp j).le))
  choose L same child using levels
  have large (x y : S) : ∃ n : ℤ, ∀ j, n ≤ j → (R j).r x y := by
    obtain ⟨i, _, hi⟩ := exists_mem_Ico_zpow
      (show 0 < dist x y + 1 by linarith [show 0 ≤ dist x y from dist_nonneg])
      (by norm_num : (1 : ℝ) < 4)
    refine ⟨i + 1, fun j hj E hE => hE x y ?_⟩
    exact (lt_trans (by linarith : dist x y < dist x y + 1) hi).trans_le
      (zpow_le_zpow_right₀ (by norm_num) hj)
  let v := EuclideanSpace.basisFun (Fin (b ^ m)) ℝ
  have vlen (i j : Fin (b ^ m)) (hij : i ≠ j) : ‖v i - v j‖ = Real.sqrt 2 := by
    calc
      _ = Real.sqrt (‖v i - v j‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = _ := by
        rw [norm_sub_sq_real, v.orthonormal.norm_eq_one i, v.orthonormal.norm_eq_one j,
          v.orthonormal.inner_eq_zero hij]
        norm_num
  have vb (i j : Fin (b ^ m)) : ‖v i - v j‖ ≤ Real.sqrt 2 := by
    by_cases hij : i = j
    · simpa [hij] using Real.sqrt_nonneg 2
    · exact (vlen i j hij).le
  choose N hN using fun x : S => large x o
  let d (x : S) (j : ℤ) := v (L j x) - v (L j o)
  have hb (x : S) (j : ℤ) : ‖d x j‖ ≤ Real.sqrt 2 := vb _ _
  let f (x : S) := fourTreeSum (N x) (d x)
  have fcut (x : S) (q : ℤ) (hq : N x ≤ q) : fourTreeSum q (d x) = f x := by
    apply fourTreeStable (hb x) (N x) q hq
    intro j hj
    simp only [d, same j x o (hN x j hj.le), sub_self]
  refine ⟨f, ?_⟩
  intro x y
  by_cases hxy : x = y
  · simp [hxy]
  have hdp : 0 < dist x y := dist_pos.mpr hxy
  have small : ∃ j : ℤ, ¬(R j).r x y := by
    obtain ⟨j, hj, _⟩ := exists_mem_Ico_zpow
      (show 0 < dist x y / (2 * A) by positivity) (by norm_num : (1 : ℝ) < 4)
    refine ⟨j, fun hconn => ?_⟩
    have hu := hdiam ((4 : ℝ) ^ j) (by positivity) x y hconn
    have hh := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * A)).mp hj
    nlinarith [show 0 < A * (4 : ℝ) ^ j by positivity]
  obtain ⟨n, hn'⟩ := large x y
  have upper : ∃ n : ℤ, ∀ j, ¬(R j).r x y → j ≤ n := by
    exact ⟨n, fun j hj => le_of_not_gt (fun hgt => hj (hn' j hgt.le))⟩
  obtain ⟨s, hs, hmax⟩ := Int.exists_greatest_of_bdd upper small
  have above (j : ℤ) (hj : s < j) : (R j).r x y := by
    by_contra hno
    exact (not_le_of_gt hj) (hmax j hno)
  have hpar := above (s + 1) (by omega)
  have hne : L s x ≠ L s y := fun he => hs (child s x y hpar he)
  let diff (j : ℤ) := v (L j x) - v (L j y)
  have hdiff (j : ℤ) : ‖diff j‖ ≤ Real.sqrt 2 := vb _ _
  have hz (j : ℤ) (hj : s < j) : diff j = 0 := by
    simp only [diff, same j x y (above j hj), sub_self]
  have hsub : (fun j => d x j - d y j) = diff := by
    funext j
    dsimp only [d, diff]
    abel
  let q := max (max (N x) (N y)) s
  have heq : dist (f x) (f y) = ‖fourTreeSum s diff‖ := by
    rw [dist_eq_norm, ← fcut x q (by dsimp [q]; omega), ← fcut y q (by dsimp [q]; omega),
      fourTreeSub (hb x) (hb y), hsub, fourTreeStable hdiff s q (le_max_right _ _) hz]
  have hdu := hdiam ((4 : ℝ) ^ (s + 1)) (by positivity) x y hpar
  rw [hp] at hdu
  have hdl : (4 : ℝ) ^ s ≤ dist x y := le_of_not_gt fun hlt => hs (fun E hE => hE x y hlt)
  rw [heq]
  constructor
  · calc
      _ ≤ (Real.sqrt 2 / (6 * A)) * (A * (4 * (4 : ℝ) ^ s)) :=
        mul_le_mul_of_nonneg_left hdu (by positivity)
      _ = ((4 : ℝ) ^ s * Real.sqrt 2) * (2 / 3) := by field_simp [ne_of_gt hAp]; ring
      _ ≤ _ := fourTreeLeading hdiff s (vlen _ _ hne)
  · calc
      _ ≤ ((4 : ℝ) ^ s * Real.sqrt 2) * (4 / 3) := fourTreeBound hdiff s
      _ ≤ (dist x y * Real.sqrt 2) * (4 / 3) := by gcongr
      _ = _ := by field_simp [ne_of_gt hAp]; ring

theorem fourTree_subclass {S : Set RealL2} (h : IsDoubling S) {A : ℝ} (hA : 1 ≤ A)
    (hdiam : ∀ r : ℝ, 0 < r → ∀ x y : S, (fourTreeChain r).r x y → dist x y ≤ A * r) :
    ∃ k : ℕ, AdmitsBiLipschitzEmbedding S k := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (8 * A) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨f, hf⟩ := fourTree_chain_embedding hb hA hm hdiam
  have hAp : 0 < A := by linarith
  exact ⟨b ^ m, f, Real.sqrt 2 / (6 * A), by positivity, 8 * A, by linarith, hf⟩



end Problem
