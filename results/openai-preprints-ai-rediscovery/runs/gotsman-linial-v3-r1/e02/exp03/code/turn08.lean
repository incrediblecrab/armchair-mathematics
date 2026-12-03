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


def rlBlocks (k b : ℕ) : Cube (k*b) ≃ (Fin k → Cube b) where
  toFun x j i := x (finProdFinEquiv (j,i))
  invFun w l := w (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2
  left_inv x := by
    funext l
    exact congrArg x (finProdFinEquiv.apply_symm_apply l)
  right_inv w := by funext j i; simp

def rlParts {α : Type*} {k : ℕ} (j : Fin (k+1)) :
    (Fin (k+1) → α) ≃ α × (Fin k → α) where
  toFun w := (w j, fun l => w (j.succAbove l))
  invFun v := j.insertNth v.1 v.2
  left_inv w := Fin.insertNth_self_removeNth j w
  right_inv v := by
    rcases v with ⟨u,w⟩
    apply Prod.ext
    · simp
    · funext l
      simp

def rlSplit {k b : ℕ} (j : Fin (k+1)) :
    Cube ((k+1)*b) ≃ Cube b × (Fin k → Cube b) :=
  (rlBlocks (k+1) b).trans (rlParts j)

theorem rlBlocks_flip {k b : ℕ} (x : Cube (k*b)) (j l : Fin k) (i : Fin b) :
    rlBlocks k b (flipAt (finProdFinEquiv (j,i)) x) l =
      if l = j then flipAt i (rlBlocks k b x l) else rlBlocks k b x l := by
  by_cases hj : l = j
  · subst l
    funext m
    by_cases hi : m = i
    · subst m
      simp [rlBlocks, flipAt]
    · simp [rlBlocks, flipAt, hi]
  · funext m
    simp [rlBlocks, flipAt, hj]

theorem rlSplit_flip {k b : ℕ} (x : Cube ((k+1)*b)) (j : Fin (k+1)) (i : Fin b) :
    rlSplit j (flipAt (finProdFinEquiv (j,i)) x) =
      (flipAt i (rlSplit j x).1, (rlSplit j x).2) := by
  apply Prod.ext
  · change rlBlocks _ _ _ j = flipAt i (rlBlocks _ _ x j)
    simp [rlBlocks_flip]
  · funext l
    change rlBlocks _ _ _ (j.succAbove l) = rlBlocks _ _ x (j.succAbove l)
    simp [rlBlocks_flip, Fin.succAbove_ne]

def rlSum {k b : ℕ} (q : Cube b → ℤ) (w : Fin k → Cube b) : ℤ :=
  ∑ l, q (w l)

def rlH {b : ℕ} (k : ℕ) (q : Cube b → ℤ) (x : Cube (k*b)) : ℤ :=
  rlSum q (rlBlocks k b x)

theorem rlH_split {k b : ℕ} (q : Cube b → ℤ) (j : Fin (k+1)) (x : Cube ((k+1)*b)) :
    rlH (k+1) q x = rlSum q (rlSplit j x).2 + q (rlSplit j x).1 := by
  rw [add_comm (rlSum q (rlSplit j x).2) (q (rlSplit j x).1)]
  change (∑ l, q (rlBlocks (k+1) b x l)) =
    q (rlBlocks (k+1) b x j) + ∑ l, q (rlBlocks (k+1) b x (j.succAbove l))
  exact Fin.sum_univ_succAbove _ _

noncomputable def rlSites (u v t : ℤ) := Finset.Ico (t - max u v) (t - min u v)

theorem rlCross (z u v t : ℤ) :
    thresholdSign ((↑(z+u) : ℝ) - (t : ℝ)) ≠
      thresholdSign ((↑(z+v) : ℝ) - (t : ℝ)) ↔ z ∈ rlSites u v t := by
  have hs (w : ℤ) : thresholdSign ((w : ℝ) - (t : ℝ)) =
      (if t ≤ w then (1 : ℝ) else -1) := by simp [thresholdSign, sub_nonneg]
  simp only [hs, rlSites, Finset.mem_Ico]
  split_ifs <;> norm_num <;> omega

theorem rlSites_card (u v t : ℤ) : (rlSites u v t).card = (u-v).natAbs := by
  rw [rlSites, Int.card_Ico]
  omega

theorem rlRound (z : ℤ) (t : ℝ) :
    thresholdSign ((z : ℝ) - t) = thresholdSign ((z : ℝ) - (⌈t⌉ : ℤ)) := by
  simp only [thresholdSign, sub_nonneg, Int.cast_le, Int.ceil_le]

noncomputable def rlF {b : ℕ} (k : ℕ) (q : Cube b → ℤ) (t : ℤ) (x : Cube (k*b)) : ℝ :=
  thresholdSign ((rlH k q x : ℝ) - (t : ℝ))

def rlCount {b : ℕ} (k : ℕ) (q : Cube b → ℤ) (z : ℤ) : ℕ :=
  (Finset.univ.filter fun w : Fin k → Cube b => rlSum q w = z).card

theorem rlCount_set {k b : ℕ} (q : Cube b → ℤ) (A : Finset ℤ) :
    (Finset.univ.filter fun w : Fin k → Cube b => rlSum q w ∈ A).card =
      ∑ z ∈ A, rlCount k q z := by
  classical
  simpa [rlCount] using (Finset.sum_fiberwise_eq_sum_filter
    (Finset.univ : Finset (Fin k → Cube b)) A (rlSum q) (fun _ => (1 : ℕ))).symm

theorem rlCuts {k b : ℕ} (q : Cube b → ℤ) (j : Fin (k+1)) (i : Fin b) (t : ℤ) :
    (sensitiveVertices (rlF (k+1) q t) (finProdFinEquiv (j,i))).card =
      ∑ u : Cube b, ∑ z ∈ rlSites (q u) (q (flipAt i u)) t, rlCount k q z := by
  classical
  let A (v : Cube b × (Fin k → Cube b)) : ℕ :=
    if rlSum q v.2 ∈ rlSites (q v.1) (q (flipAt i v.1)) t then 1 else 0
  have he (x : Cube ((k+1)*b)) :
      rlF (k+1) q t x ≠ rlF (k+1) q t (flipAt (finProdFinEquiv (j,i)) x) ↔
      rlSum q (rlSplit j x).2 ∈ rlSites (q (rlSplit j x).1) (q (flipAt i (rlSplit j x).1)) t := by
    unfold rlF
    rw [rlH_split q j x, rlH_split q j (flipAt _ x), rlSplit_flip]
    exact rlCross _ _ _ _
  calc
    _ = ∑ x, A (rlSplit j x) := by
      simp only [A, ← he, ← Finset.sum_filter]
      simp [sensitiveVertices]
    _ = ∑ v, A v := (rlSplit j).sum_comp A
    _ = ∑ u : Cube b, (Finset.univ.filter fun w : Fin k → Cube b =>
          rlSum q w ∈ rlSites (q u) (q (flipAt i u)) t).card := by
      rw [Fintype.sum_prod_type]
      simp [A]
    _ = _ := Finset.sum_congr rfl fun u _ => rlCount_set q _

noncomputable def rlWeight {b : ℕ} (q : Cube b → ℤ) (t : ℤ) (m : ℤ → ℕ) : ℕ :=
  ∑ i : Fin b, ∑ u : Cube b, ∑ z ∈ rlSites (q u) (q (flipAt i u)) t, m z

theorem rlCutSum {k b : ℕ} (q : Cube b → ℤ) (t : ℤ) :
    (∑ l : Fin ((k+1)*b), (sensitiveVertices (rlF (k+1) q t) l).card) =
      (k+1) * rlWeight q t (rlCount k q) := by
  rw [← finProdFinEquiv.sum_comp (fun l => (sensitiveVertices (rlF (k+1) q t) l).card),
    Fintype.sum_prod_type]
  simp [rlCuts, rlWeight]

theorem rlExact {k b : ℕ} (q : Cube b → ℤ) (t : ℤ) :
    averageSensitivity (rlF (k+1) q t) =
      (↑((k+1) * rlWeight q t (rlCount k q)) : ℝ) / (2 : ℝ)^((k+1)*b) := by
  unfold averageSensitivity
  rw [← Finset.sum_div, ← Nat.cast_sum, rlCutSum]

theorem rlWeight_mono {b : ℕ} (q : Cube b → ℤ) (t : ℤ) (f g : ℤ → ℕ)
    (h : ∀ i u z, z ∈ rlSites (q u) (q (flipAt i u)) t → f z ≤ g z) :
    rlWeight q t f ≤ rlWeight q t g := by
  unfold rlWeight
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun u _ =>
    Finset.sum_le_sum fun z hz => h i u z hz

theorem rlWeight_const {b : ℕ} (q : Cube b → ℤ) (t : ℤ) (M : ℕ) :
    rlWeight q t (fun _ => M) =
      (∑ i : Fin b, ∑ u : Cube b, (q u - q (flipAt i u)).natAbs) * M := by
  simp [rlWeight, Finset.sum_mul, rlSites_card, nsmul_eq_mul]



end Problem
