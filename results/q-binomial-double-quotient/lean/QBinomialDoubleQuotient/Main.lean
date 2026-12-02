import Mathlib

/-!
# Problem 7.2 of Mirzavaziri and Yaqubi (arXiv:2610.19249v1): the "in particular" question

Page 16: "Problem 7.2. Characterize the quadruples (N, k, a, b) for which [N k]_q/([a]_q[b]_q) is a
polynomial whose only negative coefficients are −1 at q¹ and at q^{D−1}. In particular, is this
always the case when [N k]_q/[a]_q is weakly increasing from q¹ to its middle coefficient?"

Page 1: "[n]_q = 1 + q + ⋯ + q^{n−1}" and
"[N k]_q = (1 − q^N)(1 − q^{N−1})⋯(1 − q^{N−k+1}) / ((1 − q^k)(1 − q^{k−1})⋯(1 − q))".
D is the degree of the double quotient (Lemma 4.1, page 5).

The answer is no: (N, k, a, b) = (30, 3, 7, 10).
-/

open Polynomial

namespace QBinomial72

/-! ### The statement -/

/-- The q-integer `[n]_q = 1 + q + ⋯ + q^(n-1)` (page 1). -/
noncomputable def qint (n : ℕ) : ℤ[X] := ∑ i ∈ Finset.range n, X ^ i

/-- `G` is the Gaussian polynomial `[N k]_q` of page 1:
`G · (1 − q^k)(1 − q^(k−1))⋯(1 − q) = (1 − q^N)(1 − q^(N−1))⋯(1 − q^(N−k+1))`.
As `ℤ[X]` is a domain, at most one `G` satisfies this. -/
def IsGaussian (N k : ℕ) (G : ℤ[X]) : Prop :=
  G * ∏ j ∈ Finset.range k, (1 - X ^ (j + 1)) = ∏ j ∈ Finset.range k, (1 - X ^ (N - j))

/-- "weakly increasing from q¹ to its middle coefficient": `u₁ ≤ u₂ ≤ ⋯ ≤ u_⌈deg U/2⌉`.
For odd degree this reaches the upper of the two middle coefficients (the stronger reading). -/
def WeaklyIncreasingToMiddle (U : ℤ[X]) : Prop :=
  ∀ s : ℕ, 1 ≤ s → 2 * (s + 1) ≤ U.natDegree + 1 → U.coeff s ≤ U.coeff (s + 1)

/-- "its only negative coefficients are −1 at q¹ and at q^{D−1}", D = deg P, in the weakest
reading: every negative coefficient is −1 and sits at q¹ or q^{D−1} (neither is required). -/
def OnlyMinusOneAtEnds (P : ℤ[X]) : Prop :=
  ∀ t : ℕ, P.coeff t < 0 → P.coeff t = -1 ∧ (t = 1 ∨ t = P.natDegree - 1)

/-- The "in particular" question of Problem 7.2, read as a conjecture with an affirmative answer.
It is restricted to the paper's search range of Section 7 (2 ≤ k ≤ N/2, 2 ≤ a ≤ b ≤ N), which
only weakens it: whenever `[N k]_q = [a]_q · U` with `U` weakly increasing from q¹ to its middle,
`[N k]_q = [a]_q [b]_q P` for a polynomial `P` whose only negative coefficients are −1 at q¹
and q^{D−1}. -/
def Question72 : Prop :=
  ∀ N k a b : ℕ, 2 ≤ k → 2 * k ≤ N → 2 ≤ a → a ≤ b → b ≤ N →
    ∀ G U : ℤ[X], IsGaussian N k G → G = qint a * U → WeaklyIncreasingToMiddle U →
      ∃ P : ℤ[X], G = qint a * qint b * P ∧ OnlyMinusOneAtEnds P

/-! ### Coefficient lists -/

/-- The polynomial `c₀ + c₁X + c₂X² + ⋯` of a coefficient list `[c₀, c₁, c₂, …]`. -/
noncomputable def toPoly : List ℤ → ℤ[X]
  | [] => 0
  | c :: l => C c + X * toPoly l

def addL : List ℤ → List ℤ → List ℤ
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => (a + b) :: addL l m

def mulL : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: l, m => addL (m.map (a * ·)) (0 :: mulL l m)

theorem toPoly_addL : ∀ l m : List ℤ, toPoly (addL l m) = toPoly l + toPoly m
  | [], m => by simp [addL, toPoly]
  | a :: l, [] => by simp [addL, toPoly]
  | a :: l, b :: m => by
    simp only [addL, toPoly, toPoly_addL l m, C_add]
    ring

theorem toPoly_map_mul (a : ℤ) : ∀ m : List ℤ, toPoly (m.map (a * ·)) = C a * toPoly m
  | [] => by simp [toPoly]
  | b :: m => by
    simp only [List.map_cons, toPoly, toPoly_map_mul a m, C_mul]
    ring

theorem toPoly_mulL : ∀ l m : List ℤ, toPoly (mulL l m) = toPoly l * toPoly m
  | [], m => by simp [mulL, toPoly]
  | a :: l, m => by
    simp only [mulL, toPoly_addL, toPoly_map_mul, toPoly, toPoly_mulL l m, C_0]
    ring

theorem coeff_toPoly : ∀ (l : List ℤ) (n : ℕ), (toPoly l).coeff n = l.getD n 0
  | [], n => by simp [toPoly]
  | c :: l, 0 => by simp [toPoly]
  | c :: l, n + 1 => by
    rw [toPoly, coeff_add, coeff_C, coeff_X_mul, coeff_toPoly l n]
    simp

theorem toPoly_replicate_zero_append (l : List ℤ) :
    ∀ n : ℕ, toPoly (List.replicate n 0 ++ l) = X ^ n * toPoly l
  | 0 => by simp
  | n + 1 => by
    simp only [List.replicate_succ, List.cons_append, toPoly, C_0, zero_add,
      toPoly_replicate_zero_append l n]
    ring

theorem toPoly_oneSub (m : ℕ) :
    toPoly (1 :: (List.replicate m 0 ++ [-1])) = 1 - X ^ (m + 1) := by
  simp only [toPoly, toPoly_replicate_zero_append, C_1, C_neg, mul_zero, add_zero]
  ring

theorem toPoly_qint : ∀ n : ℕ, toPoly (List.replicate n 1) = qint n
  | 0 => by simp [toPoly, qint]
  | n + 1 => by
    rw [qint, Finset.sum_range_succ', List.replicate_succ, toPoly, toPoly_qint n, qint,
      Finset.mul_sum]
    simp only [C_1, pow_zero, pow_succ]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring

theorem natDegree_toPoly (l : List ℤ) (n : ℕ) (hlen : l.length = n + 1) (hlast : l.getD n 0 ≠ 0) :
    (toPoly l).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_toPoly]
    exact List.getD_eq_default _ _ (by omega)
  · rwa [coeff_toPoly]

/-! ### The witness (N, k, a, b) = (30, 3, 7, 10) -/

/-- `[n k]_q` by the q-Pascal recursion, as a coefficient list (only used to produce `gL`;
the proof checks the defining product identity of page 1 directly). -/
def gaussL : ℕ → ℕ → List ℤ
  | _, 0 => [1]
  | 0, _ + 1 => []
  | n + 1, k + 1 =>
    let r := gaussL n (k + 1)
    addL (gaussL n k) (if r = [] then [] else List.replicate (k + 1) 0 ++ r)

/-- `u` with `(1 − q^n) u = w`, by `u_t = w_t + u_{t−n}`, truncated to `len` terms. -/
def divOneSub (n len : ℕ) (w : List ℤ) : List ℤ :=
  (w.foldl (fun acc wt => acc ++ [wt + (if n ≤ acc.length then acc.getD (acc.length - n) 0 else 0)]) []).take len

/-- The quotient of `v` by `[n]_q`: `v (1 − q) / (1 − q^n)`. -/
def divQint (n : ℕ) (v : List ℤ) : List ℤ :=
  divOneSub n (v.length + 1 - n) (mulL v [1, -1])

@[irreducible] def gL : List ℤ := gaussL 30 3
@[irreducible] def uL : List ℤ := divQint 7 gL
@[irreducible] def pL : List ℤ := divQint 10 uL

theorem gL_spec : mulL gL (mulL (mulL [1, -1] [1, 0, -1]) [1, 0, 0, -1])
    = mulL (mulL (1 :: (List.replicate 29 0 ++ [-1])) (1 :: (List.replicate 28 0 ++ [-1])))
        (1 :: (List.replicate 27 0 ++ [-1])) := by decide +kernel

theorem uL_spec : mulL (List.replicate 7 1) uL = gL := by decide +kernel
theorem pL_spec : mulL (List.replicate 10 1) pL = uL := by decide +kernel
theorem uL_len : uL.length = 76 ∧ uL.getD 75 0 ≠ 0 := by decide +kernel
theorem pL_len : pL.length = 67 ∧ pL.getD 66 0 ≠ 0 := by decide +kernel
theorem uL_mono : ∀ s < 38, 1 ≤ s → uL.getD s 0 ≤ uL.getD (s + 1) 0 := by decide +kernel
theorem pL_11 : pL.getD 11 0 = -1 := by decide +kernel
theorem prod_10_0 : (mulL (List.replicate 7 1) (List.replicate 10 1)).getD 0 0 = 1 := by decide +kernel

theorem isGaussian_30_3 : IsGaussian 30 3 (toPoly gL) := by
  have h1 : (∏ j ∈ Finset.range 3, (1 - X ^ (j + 1) : ℤ[X]))
      = toPoly (mulL (mulL [1, -1] [1, 0, -1]) [1, 0, 0, -1]) := by
    rw [toPoly_mulL, toPoly_mulL]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, toPoly, C_1, C_0, C_neg]
    ring
  have h2 : (∏ j ∈ Finset.range 3, (1 - X ^ (30 - j) : ℤ[X]))
      = toPoly (mulL (mulL (1 :: (List.replicate 29 0 ++ [-1])) (1 :: (List.replicate 28 0 ++ [-1])))
          (1 :: (List.replicate 27 0 ++ [-1]))) := by
    rw [toPoly_mulL, toPoly_mulL, toPoly_oneSub, toPoly_oneSub, toPoly_oneSub]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    norm_num
  rw [IsGaussian, h1, h2, ← toPoly_mulL, gL_spec]

theorem natDegree_u : (toPoly uL).natDegree = 75 :=
  natDegree_toPoly uL 75 uL_len.1 uL_len.2

theorem natDegree_p : (toPoly pL).natDegree = 66 :=
  natDegree_toPoly pL 66 pL_len.1 pL_len.2

theorem weaklyIncreasing_u : WeaklyIncreasingToMiddle (toPoly uL) := by
  intro s hs1 hs2
  rw [natDegree_u] at hs2
  rw [coeff_toPoly, coeff_toPoly]
  exact uL_mono s (by omega) hs1

theorem g_eq : toPoly gL = qint 7 * toPoly uL := by
  rw [← toPoly_qint, ← toPoly_mulL, uL_spec]

theorem g_eq' : toPoly gL = qint 7 * qint 10 * toPoly pL := by
  rw [← toPoly_qint, ← toPoly_qint, mul_assoc, ← toPoly_mulL, pL_spec, ← toPoly_mulL, uL_spec]

/-- The witness: `[30 3]_q / [7]_q` (degree 75) is weakly increasing from q¹ to its middle, but
`[30 3]_q / ([7]_q [10]_q)` (degree D = 66) has the coefficient −1 at q¹¹, which is neither q¹
nor q^{D−1} = q⁶⁵. -/
theorem not_question72 : ¬ Question72 := by
  intro h
  obtain ⟨P, hP, hneg⟩ := h 30 3 7 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (toPoly gL) (toPoly uL) isGaussian_30_3 g_eq weaklyIncreasing_u
  have hne : (qint 7 * qint 10 : ℤ[X]) ≠ 0 := by
    intro h0
    have := congrArg (fun p : ℤ[X] => p.coeff 0) h0
    simp only [← toPoly_qint, ← toPoly_mulL, coeff_toPoly, coeff_zero] at this
    rw [prod_10_0] at this
    exact one_ne_zero this
  have hPeq : P = toPoly pL := mul_left_cancel₀ hne (hP.symm.trans g_eq')
  rw [hPeq] at hneg
  have h11 := hneg 11 (by rw [coeff_toPoly, pL_11]; norm_num)
  rw [natDegree_p] at h11
  omega

end QBinomial72
