import ChenCluster.Laurent
import ChenCluster.Unique

/-!
# The counterexample: type A₇, M = x₅ · x₃¹⁴ after eight mutations

Initial seed: the exchange matrix `B0` of the decagon triangulation
(a, b, c, d, e, f, z) = (p₀₄, p₁₃, p₁₄, p₆₈, p₀₆, p₀₈, p₀₅), with the variables of ℱ as cluster.
The mutation sequence 2, 0, 1, 6, 4, 2, 3, 5 reaches a cluster whose entries 3 and 5 are the
cluster variables of the diagonals 37 and 29 (they do not cross). Each mutation step is certified:
the new cluster variable is given as a Laurent list `L'`, and the kernel checks
L' · x_k = ∏ x_j^{[b_jk]₊} + ∏ x_j^{[−b_jk]₊} coefficientwise (`stepOK`). The Laurent expansion of
M = x₅ x₃¹⁴ is the formal product L29 · L37¹⁴; only three of its coefficients are computed, through
`truncPow` (exact inside boxes, `truncPow_spec`).
-/

namespace ChenCluster

open MvPolynomial

def B0 : Matrix (Fin 7) (Fin 7) ℤ := !![0, 0, -1, 0, 0, 0, -1; 0, 0, -1, 0, 0, 0, 0; 1, 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, -1, 1, 0; 0, 0, 0, 1, 0, -1, 1; 0, 0, 0, -1, 1, 0, 0; 1, 0, 0, 0, -1, 0, 0]
def mutSteps : List (Fin 7 × LP) := [
  (2, [([0, 0, -1, 0, 0, 0, 0], 1), ([1, 1, -1, 0, 0, 0, 0], 1)]),
  (0, [([-1, 0, -1, 0, 0, 0, 0], 1), ([-1, 0, 0, 0, 0, 0, 1], 1), ([0, 1, -1, 0, 0, 0, 0], 1)]),
  (1, [([0, -1, -1, 0, 0, 0, 0], 1), ([0, -1, 0, 0, 0, 0, 0], 1), ([1, 0, -1, 0, 0, 0, 0], 1)]),
  (6, [([-1, 0, -1, 0, 1, 0, -1], 1), ([-1, 0, 0, 0, 1, 0, 0], 1), ([0, 0, -1, 0, 0, 0, -1], 1), ([0, 1, -1, 0, 1, 0, -1], 1), ([1, 1, -1, 0, 0, 0, -1], 1)]),
  (4, [([-1, 0, -1, 0, 0, 1, -1], 1), ([-1, 0, 0, 0, 0, 1, 0], 1), ([0, 0, -1, 0, -1, 1, -1], 1), ([0, 0, -1, 1, -1, 0, 0], 1), ([0, 1, -1, 0, 0, 1, -1], 1), ([1, 1, -1, 0, -1, 1, -1], 1), ([1, 1, -1, 1, -1, 0, 0], 1)]),
  (2, [([-1, -1, -1, 0, 0, 1, -1], 1), ([-1, -1, 0, 0, 0, 1, -1], 1), ([-1, -1, 0, 0, 0, 1, 0], 1), ([-1, -1, 1, 0, 0, 1, 0], 1), ([0, -1, -1, 0, -1, 1, -1], 1), ([0, -1, -1, 1, -1, 0, 0], 1), ([0, -1, 0, 0, -1, 1, -1], 1), ([0, -1, 0, 1, -1, 0, 0], 1), ([0, 0, -1, 0, 0, 1, -1], 1), ([1, 0, -1, 0, -1, 1, -1], 1), ([1, 0, -1, 1, -1, 0, 0], 1)]),
  (3, [([-1, 0, -1, -1, 0, 1, -1], 1), ([-1, 0, -1, -1, 1, 0, -1], 1), ([-1, 0, 0, -1, 0, 1, 0], 1), ([-1, 0, 0, -1, 1, 0, 0], 1), ([0, 0, -1, -1, -1, 1, -1], 1), ([0, 0, -1, -1, 0, 0, -1], 1), ([0, 0, -1, 0, -1, 0, 0], 1), ([0, 1, -1, -1, 0, 1, -1], 1), ([0, 1, -1, -1, 1, 0, -1], 1), ([1, 1, -1, -1, -1, 1, -1], 1), ([1, 1, -1, -1, 0, 0, -1], 1), ([1, 1, -1, 0, -1, 0, 0], 1)]),
  (5, [([-1, -1, -1, 0, 0, 0, -1], 1), ([-1, -1, 0, 0, 0, 0, -1], 1), ([-1, -1, 0, 0, 0, 0, 0], 1), ([-1, -1, 1, 0, 0, 0, 0], 1), ([0, -1, -1, 0, -1, 0, -1], 1), ([0, -1, -1, 0, 0, -1, 0], 1), ([0, -1, -1, 1, -1, -1, 0], 1), ([0, -1, 0, 0, -1, 0, -1], 1), ([0, -1, 0, 0, 0, -1, 0], 1), ([0, -1, 0, 1, -1, -1, 0], 1), ([0, 0, -1, 0, 0, 0, -1], 1), ([1, 0, -1, 0, -1, 0, -1], 1), ([1, 0, -1, 0, 0, -1, 0], 1), ([1, 0, -1, 1, -1, -1, 0], 1)])]
def lo : List (List ℤ) := [[-21, -7, -9, -15, -1, -14, -9], [-20, -6, -9, -15, 0, -13, -9], [-19, -5, -9, -15, 1, -12, -9], [-18, -4, -9, -15, 2, -11, -9], [-17, -3, -9, -15, 3, -10, -9], [-16, -2, -9, -15, 4, -9, -9], [-15, -1, -9, -15, 5, -8, -9], [-14, 0, -9, -15, 6, -7, -9], [-13, 1, -9, -15, 7, -6, -9], [-12, 2, -9, -15, 8, -5, -9], [-11, 3, -9, -15, 9, -4, -9], [-10, 4, -9, -15, 10, -3, -9], [-9, 5, -9, -15, 11, -2, -9], [-8, 6, -9, -15, 12, -1, -9], [-7, 7, -9, -15, 13, 0, -9]]
def hi : List (List ℤ) := [[9, 8, 7, 0, 28, 1, 8], [8, 8, 6, -1, 27, 1, 7], [7, 8, 5, -2, 26, 1, 6], [6, 8, 4, -3, 25, 1, 5], [5, 8, 3, -4, 24, 1, 4], [4, 8, 2, -5, 23, 1, 3], [3, 8, 1, -6, 22, 1, 2], [2, 8, 0, -7, 21, 1, 1], [1, 8, -1, -8, 20, 1, 0], [0, 8, -2, -9, 19, 1, -1], [-1, 8, -3, -10, 18, 1, -2], [-2, 8, -4, -11, 17, 1, -3], [-3, 8, -5, -12, 16, 1, -4], [-4, 8, -6, -13, 15, 1, -5], [-5, 8, -7, -14, 14, 1, -6]]

/-! ### Certified mutation steps -/

/-- ∏_j Ls_j^{e_j}, as a Laurent list. -/
def monLP (Ls : Fin 7 → LP) (e : Fin 7 → ℕ) : LP :=
  mulLP (powLP (Ls 0) (e 0)) (mulLP (powLP (Ls 1) (e 1)) (mulLP (powLP (Ls 2) (e 2))
    (mulLP (powLP (Ls 3) (e 3)) (mulLP (powLP (Ls 4) (e 4))
      (mulLP (powLP (Ls 5) (e 5)) (powLP (Ls 6) (e 6)))))))

theorem ev_monLP (Ls : Fin 7 → LP) (e : Fin 7 → ℕ) : ev (monLP Ls e) = ∏ j, ev (Ls j) ^ e j := by
  simp only [monLP, ev_mulLP, ev_powLP, Fin.prod_univ_seven, mul_assoc]

def sumC (p : LP) : ℤ := (p.map (·.2)).sum

/-- One certified mutation step at k with new variable L'. -/
def stepOK (Ls : Fin 7 → LP) (B : Matrix (Fin 7) (Fin 7) ℤ) (k : Fin 7) (L' : LP) : Bool :=
  bndB (Ls k) && decide (0 < sumC (Ls k)) &&
    eqLP (mulLP L' (Ls k)) (monLP Ls (fun j => (B j k).toNat) ++ monLP Ls (fun j => (-B j k).toNat))

theorem stepOK_spec (Ls : Fin 7 → LP) (B : Matrix (Fin 7) (Fin 7) ℤ) (k : Fin 7) (L' : LP)
    (h : stepOK Ls B k L' = true) :
    ev L' = (∏ j, ev (Ls j) ^ (B j k).toNat + ∏ j, ev (Ls j) ^ (-B j k).toNat) / ev (Ls k) := by
  simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hb, hpos⟩, heq⟩ := h
  have hne := ev_ne_zero _ hb hpos
  have := ev_eq_of_eqLP heq
  rw [ev_mulLP, ev_append, ev_monLP, ev_monLP] at this
  rw [eq_div_iff hne]
  exact this

def allOK : (Fin 7 → LP) → Matrix (Fin 7) (Fin 7) ℤ → List (Fin 7 × LP) → Bool
  | _, _, [] => true
  | Ls, B, (k, L') :: rest => stepOK Ls B k L' && allOK (Function.update Ls k L') (matMut B k) rest

def finalLs : (Fin 7 → LP) → Matrix (Fin 7) (Fin 7) ℤ → List (Fin 7 × LP) → Fin 7 → LP
  | Ls, _, [] => Ls
  | Ls, B, (k, L') :: rest => finalLs (Function.update Ls k L') (matMut B k) rest

theorem run_spec : ∀ (steps : List (Fin 7 × LP)) (Ls : Fin 7 → LP) (B : Matrix (Fin 7) (Fin 7) ℤ),
    allOK Ls B steps = true →
    (mutSeq ((fun i => ev (Ls i)), B) (steps.map Prod.fst)).1 = fun i => ev (finalLs Ls B steps i)
  | [], Ls, B, _ => rfl
  | (k, L') :: rest, Ls, B, h => by
    simp only [allOK, Bool.and_eq_true] at h
    have hs := stepOK_spec Ls B k L' h.1
    have hstep : seedMut ((fun i => ev (Ls i)), B) k =
        ((fun i => ev (Function.update Ls k L' i)), matMut B k) := by
      simp only [seedMut, varMut]
      congr 1
      funext i
      by_cases hik : i = k
      · subst hik
        simp [hs]
      · simp [Function.update_of_ne hik]
    simp only [List.map_cons, mutSeq, List.foldl_cons]
    rw [hstep]
    exact run_spec rest _ _ h.2

/-! ### The initial seed and the run -/

def unitE (i : Fin 7) : Exp := List.ofFn (fun j : Fin 7 => if j = i then 1 else 0)

def Ls0 : Fin 7 → LP := fun i => [(unitE i, 1)]

theorem ev_Ls0 (i : Fin 7) : ev (Ls0 i) = initCluster 7 i := by
  have ht : toFun (unitE i) = fun j => if j = i then 1 else 0 := by
    have := toFun_ofFn (fun j : Fin 7 => if j = i then (1 : ℤ) else 0)
    exact this
  simp only [ev, Ls0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Int.cast_one, one_mul, ht, initCluster, lmon]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem allOK0 : allOK Ls0 B0 mutSteps = true := by decide +kernel

def L37 : LP := (mutSteps.getD 6 (0, [])).2
def L29 : LP := (mutSteps.getD 7 (0, [])).2

theorem final3 : finalLs Ls0 B0 mutSteps 3 = L37 := by decide +kernel
theorem final5 : finalLs Ls0 B0 mutSteps 5 = L29 := by decide +kernel

/-- The mutation directions 2, 0, 1, 6, 4, 2, 3, 5. -/
def seq0 : List (Fin 7) := mutSteps.map Prod.fst

/-- x₃¹⁴ x₅: the cluster monomial p₃₇¹⁴ p₂₉. -/
def aExp : Fin 7 → ℕ := ![0, 0, 0, 14, 0, 1, 0]

theorem M0_eq : clusterMonomial B0 seq0 aExp = ev (mulLP L29 (powLP L37 14)) := by
  have hrun := run_spec mutSteps Ls0 B0 allOK0
  have hinit : (fun i => ev (Ls0 i)) = initCluster 7 := funext ev_Ls0
  unfold clusterMonomial seq0
  rw [← hinit, hrun, Fin.prod_univ_seven, ev_mulLP, ev_powLP]
  simp only [aExp, final3, final5]
  simp
  ring

/-! ### Three coefficients of the expansion -/

/-- The Laurent expansion of M: the coefficients of the formal product L29 · L37¹⁴. -/
noncomputable def c0 : (Fin 7 → ℤ) →₀ ℤ := toFinsupp (mulLP L29 (powLP L37 14))

theorem c0_expansion : IsLaurentExpansion (clusterMonomial B0 seq0 aExp) c0 := by
  unfold IsLaurentExpansion c0
  rw [toFinsupp_sum, M0_eq]

/-- a⁻⁶ b⁷ c⁻⁸ d⁻¹⁴ e¹³ f⁰ z^q. -/
def alphaE (q : ℤ) : Exp := [-6, 7, -8, -14, 13, 0, q]

def valueAt (a : Exp) : ℤ :=
  (L29.map (fun x => x.2 * coeffOf (truncPow L37 lo hi 14) (subE a x.1))).sum

theorem boxes_ok : boxesOK L37 lo hi 14 = true := by decide +kernel

theorem inbox_targets : ∀ q ∈ [(-9 : ℤ), -8, -7], ∀ x ∈ L29,
    inBox (lo.getD 14 []) (hi.getD 14 []) (subE (alphaE q) x.1) = true := by decide +kernel

theorem val9 : valueAt (alphaE (-9)) = 189189 := by decide +kernel
theorem val8 : valueAt (alphaE (-8)) = 93522 := by decide +kernel
theorem val7 : valueAt (alphaE (-7)) = 48048 := by decide +kernel

theorem c0_at (q : ℤ) (hq : q ∈ [(-9 : ℤ), -8, -7]) : c0 (toFun (alphaE q)) = valueAt (alphaE q) := by
  have hlen : (alphaE q).length = 7 := rfl
  have hof : List.ofFn (toFun (alphaE q)) = alphaE q :=
    ((toFun_eq_iff hlen (toFun (alphaE q))).mp rfl).symm
  rw [c0, toFinsupp_apply _ (WF_mulLP _ _), hof, coeffOf_mulLP _ _ _ (WF_powLP _ _) hlen]
  unfold valueAt
  refine congrArg List.sum (List.map_congr_left (fun x hx => ?_))
  rw [truncPow_spec L37 lo hi 14 boxes_ok 14 le_rfl _ (length_subE _ _) (inbox_targets q hq x hx)]

theorem not_logConcave_c0 : ¬ LogConcave c0 := by
  intro h
  have hlc := h (toFun (alphaE (-8))) 6
  have e1 : toFun (alphaE (-8)) - Pi.single 6 1 = toFun (alphaE (-9)) := by
    funext i
    fin_cases i <;> rfl
  have e2 : toFun (alphaE (-8)) + Pi.single 6 1 = toFun (alphaE (-7)) := by
    funext i
    fin_cases i <;> rfl
  rw [e1, e2, c0_at _ (by simp), c0_at _ (by simp), c0_at _ (by simp), val9, val8, val7] at hlc
  norm_num at hlc

/-- The Laurent expansion of x₃¹⁴ x₅ (unique by `expansion_unique`) is not log-concave. -/
theorem not_laurentLogConcave_M0 : ¬ LaurentLogConcave (clusterMonomial B0 seq0 aExp) := by
  rw [laurentLogConcave_iff c0_expansion]
  exact not_logConcave_c0

/-! ### Type A₇ -/

theorem skew_B0 : IsSkewSymmetric B0 := by
  unfold IsSkewSymmetric
  decide +kernel

/-- The labelling of the path: σ i is the i-th vertex along it. -/
def σpath : Equiv.Perm (Fin 7) where
  toFun := ![1, 2, 0, 6, 4, 3, 5]
  invFun := ![2, 0, 1, 5, 4, 6, 3]
  left_inv := by decide
  right_inv := by decide

theorem typeA_B0 : IsTypeA B0 := by
  refine ⟨[3], σpath, ?_⟩
  decide +kernel

/-! ### The disproof -/

/-- Conjecture 5.11(1) is false, whatever the definition of unimodality: in type A₇, with the initial
seed `B0`, the cluster monomial x₃¹⁴ x₅ (= p₃₇¹⁴ p₂₉) is not log-concave. -/
theorem not_conjecture511 (U : ∀ n : ℕ, Fn n → Prop) : ¬ Conjecture511 U := by
  intro h
  exact not_logConcave_c0
    ((h 7 (by norm_num) B0 skew_B0 typeA_B0 seq0 aExp).1 c0 c0_expansion)

end ChenCluster
