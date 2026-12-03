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


open Filter Topology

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

theorem rlTranslate (u v t : ℤ) (m : ℤ → ℝ) :
    (∑ r ∈ rlSites u v 0, m (t+r)) = ∑ z ∈ rlSites u v t, m z := by
  apply Finset.sum_bij (fun r _ => t+r)
  · intro r hr
    simp only [rlSites, Finset.mem_Ico] at hr ⊢
    omega
  · intro r _ s _ he
    omega
  · intro z hz
    refine ⟨z-t, ?_, by omega⟩
    simp only [rlSites, Finset.mem_Ico] at hz ⊢
    omega
  · intro r _
    rfl

noncomputable def rlKernel {b : ℕ} (q : Cube b → ℤ) (m : ℤ → ℝ) (t : ℤ) : ℝ :=
  ∑ i : Fin b, ∑ u : Cube b, ∑ r ∈ rlSites (q u) (q (flipAt i u)) 0, m (t+r)

theorem rlKernel_count {b : ℕ} (q : Cube b → ℤ) (m : ℤ → ℕ) (t : ℤ) (a : ℝ) :
    rlKernel q (fun z => a * (m z : ℝ)) t = a * (rlWeight q t m : ℝ) := by
  simp only [rlKernel, rlWeight, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro u _
  exact rlTranslate _ _ _ (fun z => a * (m z : ℝ))

noncomputable def rlAtom {b : ℕ} (q : Cube b → ℤ) (k : ℕ) (z : ℤ) : ℝ :=
  (((k : ℝ)+1) / (2 : ℝ)^((k+1)*b) / Real.sqrt ((k : ℝ)+1)) * (rlCount k q z : ℝ)

theorem rlScaled {b : ℕ} (q : Cube b → ℤ) (k : ℕ) (t : ℤ) :
    averageSensitivity (rlF (k+1) q t) / Real.sqrt ((k : ℝ)+1) =
      rlKernel q (rlAtom q k) t := by
  unfold rlAtom
  rw [rlKernel_count, rlExact]
  push_cast
  ring

theorem rlKernel_limit {b : ℕ} (q : Cube b → ℤ) (p : ℕ → ℤ → ℝ)
    (c : ℕ → ℤ) (L : ℝ)
    (h : ∀ r : ℤ, Tendsto (fun k => p k (c k+r)) atTop (𝓝 L)) :
    Tendsto (fun k => rlKernel q (p k) (c k)) atTop (𝓝 (rlKernel q (fun _ => L) 0)) := by
  unfold rlKernel
  first | apply tendsto_finsetSum | apply tendsto_finset_sum
  intro i _
  first | apply tendsto_finsetSum | apply tendsto_finset_sum
  intro u _
  first | apply tendsto_finsetSum | apply tendsto_finset_sum
  intro r _
  exact h r

theorem rlPeak_limit {b : ℕ} (q : Cube b → ℤ) (U : ℕ → ℝ) (c : ℕ → ℤ) (L : ℝ)
    (hub : ∀ k z, rlAtom q k z ≤ U k) (hu : Tendsto U atTop (𝓝 L))
    (hc : ∀ r : ℤ, Tendsto (fun k => rlAtom q k (c k+r)) atTop (𝓝 L)) :
    Tendsto (fun k : ℕ => ⨆ t : ℤ,
      averageSensitivity (rlF (k+1) q t) / Real.sqrt ((k : ℝ)+1))
      atTop (𝓝 (rlKernel q (fun _ => L) 0)) := by
  let F (k : ℕ) (t : ℤ) :=
    averageSensitivity (rlF (k+1) q t) / Real.sqrt ((k : ℝ)+1)
  have H (k : ℕ) (t : ℤ) : F k t ≤ rlKernel q (fun _ => U k) 0 := by
    change averageSensitivity _ / _ ≤ _
    rw [rlScaled]
    unfold rlKernel
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun u _ =>
      Finset.sum_le_sum fun r _ => hub k _
  change Tendsto (fun k => ⨆ t : ℤ, F k t) atTop _
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (rlKernel_limit q (rlAtom q) c L hc)
    (rlKernel_limit q (fun k _ => U k) (fun _ => 0) L (fun _ => hu))
  · intro k
    have hb : BddAbove (Set.range (F k)) := by
      refine ⟨rlKernel q (fun _ => U k) 0, ?_⟩
      rintro _ ⟨t, rfl⟩
      exact H k t
    exact (rlScaled q k (c k)).symm.le.trans (le_ciSup hb (c k))
  · intro k
    exact ciSup_le (H k)



end Problem
