```lean
section RiccatiGraph

variable {H M N : Type}
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup M] [NormedSpace ℂ M]
  [NormedAddCommGroup N] [NormedSpace ℂ N]

def riccatiGraph (e : H ≃L[ℂ] (M × N)) (X : M →L[ℂ] N) : Submodule ℂ H :=
  let Q := ContinuousLinearMap.snd ℂ M N - X.comp (ContinuousLinearMap.fst ℂ M N)
  (Q.comp e.toContinuousLinearMap).toLinearMap.ker

theorem mem_riccatiGraph (e : H ≃L[ℂ] (M × N)) (X : M →L[ℂ] N) (z : H) :
    z ∈ riccatiGraph e X ↔ (e z).2 = X (e z).1 := by
  change (e z).2 - X (e z).1 = 0 ↔ _
  exact sub_eq_zero

theorem riccatiGraph_invariant_iff
    (e : H ≃L[ℂ] (M × N)) (T : H →L[ℂ] H)
    (A : M →L[ℂ] M) (E : N →L[ℂ] M) (C : M →L[ℂ] N) (D : N →L[ℂ] N)
    (hT : ∀ z : H, e (T z) =
      (A (e z).1 + E (e z).2, C (e z).1 + D (e z).2)) (X : M →L[ℂ] N) :
    (∀ z ∈ riccatiGraph e X, T z ∈ riccatiGraph e X) ↔
      X.comp A - D.comp X = C - X.comp (E.comp X) := by
  have alg (a b c d : N) : a - b = c - d ↔ c + b = a + d := by
    constructor
    · intro h
      calc
        c + b = (c - d) + b + d := by abel
        _ = a + d := by rw [← h]; abel
    · intro h
      calc
        a - b = (a + d) - b - d := by abel
        _ = c - d := by rw [← h]; abel
  constructor
  · intro hi
    ext m
    let z := e.symm (m, X m)
    have he : e z = (m, X m) := e.apply_symm_apply _
    have hz : z ∈ riccatiGraph e X := (mem_riccatiGraph e X z).mpr (by rw [he])
    have ht := (mem_riccatiGraph e X (T z)).mp (hi z hz)
    rw [hT, he] at ht
    change X (A m) - D (X m) = C m - X (E (X m))
    apply (alg _ _ _ _).mpr
    change C m + D (X m) = X (A m + E (X m)) at ht
    simpa only [map_add] using ht
  · intro hX z hz
    have hz' := (mem_riccatiGraph e X z).mp hz
    apply (mem_riccatiGraph e X (T z)).mpr
    rw [hT]
    change C (e z).1 + D (e z).2 = X (A (e z).1 + E (e z).2)
    rw [hz', map_add]
    apply (alg _ _ _ _).mp
    exact congrArg (fun B : M →L[ℂ] N => B (e z).1) hX

theorem invariant_of_riccati_solution [Nontrivial M] [Nontrivial N]
    (e : H ≃L[ℂ] (M × N)) (T : H →L[ℂ] H)
    (A : M →L[ℂ] M) (E : N →L[ℂ] M) (C : M →L[ℂ] N) (D : N →L[ℂ] N)
    (hT : ∀ z : H, e (T z) =
      (A (e z).1 + E (e z).2, C (e z).1 + D (e z).2)) (X : M →L[ℂ] N)
    (hX : X.comp A - D.comp X = C - X.comp (E.comp X)) :
    ∃ K : Submodule ℂ H, IsClosed (K : Set H) ∧ K ≠ ⊥ ∧ K ≠ ⊤ ∧
      ∀ z ∈ K, T z ∈ K := by
  refine ⟨riccatiGraph e X, ?_, ?_, ?_, (riccatiGraph_invariant_iff e T A E C D hT X).mpr hX⟩
  · exact ((ContinuousLinearMap.snd ℂ M N -
      X.comp (ContinuousLinearMap.fst ℂ M N)).comp e.toContinuousLinearMap).isClosed_ker
  · obtain ⟨m, hm⟩ := exists_ne (0 : M)
    have hz : e.symm (m, X m) ∈ riccatiGraph e X :=
      (mem_riccatiGraph e X _).mpr (by simp)
    intro he
    rw [he] at hz
    have hz0 : e.symm (m, X m) = 0 := by simpa using hz
    exact hm (by simpa using congrArg (fun w : H => (e w).1) hz0)
  · obtain ⟨n, hn⟩ := exists_ne (0 : N)
    intro he
    have hz : e.symm (0, n) ∈ riccatiGraph e X := by rw [he]; trivial
    exact hn (by simpa using (mem_riccatiGraph e X _).mp hz)

variable [CompleteSpace N]

set_option maxHeartbeats 3000000 in
theorem riccati_solution_of_summable_corrections
    (A : M →L[ℂ] M) (E : N →L[ℂ] M) (C : M →L[ℂ] N) (D : N →L[ℂ] N)
    (X : ℕ → M →L[ℂ] N) (habs : Summable fun n => ‖X n‖)
    (h0 : (X 0).comp A - D.comp (X 0) = C)
    (hstep : ∀ n : ℕ, (X (n+1)).comp A - D.comp (X (n+1)) =
      -(∑' k : {p : ℕ × ℕ // p.1 + p.2 = n},
        (X k.val.1).comp (E.comp (X k.val.2)))) :
    let S := ∑' n, X n
    S.comp A - D.comp S = C - S.comp (E.comp S) := by
  classical
  let S : M →L[ℂ] N := ∑' n, X n
  let L : (M →L[ℂ] N) →L[ℂ] (M →L[ℂ] N) :=
    (ContinuousLinearMap.compL ℂ M M N).flip A - ContinuousLinearMap.compL ℂ M N N D
  let b (p : ℕ × ℕ) : M →L[ℂ] N := (X p.1).comp (E.comp (X p.2))
  let d (n : ℕ) : M →L[ℂ] N := ∑' k : {p : ℕ × ℕ // p.1 + p.2 = n}, b k.val
  let leftQ (U : M →L[ℂ] N) : (M →L[ℂ] N) →L[ℂ] (M →L[ℂ] N) :=
    ((ContinuousLinearMap.compL ℂ M M N) U).comp ((ContinuousLinearMap.compL ℂ M N M) E)
  let rightQ (V : M →L[ℂ] N) : (M →L[ℂ] N) →L[ℂ] (M →L[ℂ] N) :=
    (ContinuousLinearMap.compL ℂ M M N).flip (E.comp V)
  have hs : Summable X := habs.of_norm
  have hm : Summable fun p : ℕ × ℕ => ‖X p.1‖ * ‖X p.2‖ :=
    summable_mul_of_summable_norm (f := fun i : ℕ => ‖X i‖) (g := fun j : ℕ => ‖X j‖)
      (by simpa using habs) (by simpa using habs)
  have hb : Summable b := by
    apply Summable.of_norm_bounded (hm.mul_right ‖E‖)
    intro p
    calc
      ‖b p‖ ≤ ‖X p.1‖ * ‖E.comp (X p.2)‖ := (X p.1).opNorm_comp_le _
      _ ≤ ‖X p.1‖ * (‖E‖ * ‖X p.2‖) :=
        mul_le_mul_of_nonneg_left (E.opNorm_comp_le _) (norm_nonneg _)
      _ = _ := by
        change ‖X p.1‖ * (‖E‖ * ‖X p.2‖) = (‖X p.1‖ * ‖X p.2‖) * ‖E‖
        ring
  have hprod : (∑' p, b p) = S.comp (E.comp S) := by
    calc
      _ = ∑' i, ∑' j, b (i,j) := hb.tsum_prod
      _ = ∑' i, rightQ S (X i) := by
        apply tsum_congr
        intro i
        exact ((leftQ (X i)).map_tsum hs).symm
      _ = _ := ((rightQ S).map_tsum hs).symm
  have hd : (∑' n, d n) = ∑' p, b p := by
    let e := Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ => p.1 + p.2)
    have hbe : Summable (b ∘ e) := e.summable_iff.mpr hb
    calc
      _ = ∑' w, (b ∘ e) w := hbe.tsum_sigma.symm
      _ = _ := e.tsum_eq b
  have hL0 : L (X 0) = C := h0
  have hLstep : ∀ n : ℕ, L (X (n+1)) = -d n := hstep
  change L S = C - S.comp (E.comp S)
  calc
    L S = ∑' n, L (X n) := L.map_tsum hs
    _ = L (X 0) + ∑' n, L (X (n+1)) := (L.summable hs).tsum_eq_zero_add
    _ = C - S.comp (E.comp S) := by
      simp only [hL0, hLstep, tsum_neg, hd, hprod, sub_eq_add_neg]

set_option maxHeartbeats 1500000 in
theorem riccati_small_solution
    (A : M →L[ℂ] M) (E : N →L[ℂ] M) (C : M →L[ℂ] N) (D : N →L[ℂ] N)
    (R : (M →L[ℂ] N) →L[ℂ] (M →L[ℂ] N))
    (hR : ∀ Z, (R Z).comp A - D.comp (R Z) = Z)
    (hsmall : 4 * ‖R‖ ^ 2 * ‖E‖ * ‖C‖ < 1) :
    ∃ X : M →L[ℂ] N, ‖X‖ ≤ 2 * ‖R‖ * ‖C‖ ∧
      X.comp A - D.comp X = C - X.comp (E.comp X) := by
  let ρ := 2 * ‖R‖ * ‖C‖
  let K : NNReal := ⟨4 * ‖R‖ ^ 2 * ‖E‖ * ‖C‖, by positivity⟩
  let Q (X Y : M →L[ℂ] N) := X.comp (E.comp Y)
  let F (X : M →L[ℂ] N) := R (C - Q X X)
  let s := Metric.closedBall (0 : M →L[ℂ] N) ρ
  have hρ : 0 ≤ ρ := mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg R)) (norm_nonneg C)
  have mem (X : M →L[ℂ] N) : X ∈ s ↔ ‖X‖ ≤ ρ := by
    change dist X 0 ≤ ρ ↔ _
    rw [dist_zero_right]
  have hQ (X Y : M →L[ℂ] N) : ‖Q X Y‖ ≤ ‖X‖ * (‖E‖ * ‖Y‖) :=
    (X.opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_left (E.opNorm_comp_le Y) (norm_nonneg X))
  have hd (X Y : M →L[ℂ] N) :
      Q X X - Q Y Y = Q (X - Y) X + Q Y (X - Y) := by
    ext m
    change X (E (X m)) - Y (E (Y m)) =
      (X (E (X m)) - Y (E (X m))) + Y (E (X m - Y m))
    simp only [map_sub]
    abel
  have hball : Set.MapsTo F s s := by
    intro X hX
    apply (mem _).mpr
    have hx := (mem X).mp hX
    calc
      ‖F X‖ ≤ ‖R‖ * ‖C - Q X X‖ := R.le_opNorm _
      _ ≤ ‖R‖ * (‖C‖ + ‖X‖ * (‖E‖ * ‖X‖)) :=
        mul_le_mul_of_nonneg_left
          ((norm_sub_le _ _).trans (add_le_add le_rfl (hQ X X))) (norm_nonneg R)
      _ ≤ ‖R‖ * (‖C‖ + ρ * (‖E‖ * ρ)) := by gcongr
      _ = ‖R‖ * ‖C‖ + (4 * ‖R‖ ^ 2 * ‖E‖ * ‖C‖) * (‖R‖ * ‖C‖) := by
        dsimp [ρ]; ring
      _ ≤ ‖R‖ * ‖C‖ + 1 * (‖R‖ * ‖C‖) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hsmall.le
          (mul_nonneg (norm_nonneg R) (norm_nonneg C)))
      _ = ρ := by dsimp [ρ]; ring
  have hcon : ContractingWith K (Set.MapsTo.restrict F s s hball) := by
    refine ⟨hsmall, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (F x.val) (F y.val) ≤ (K : ℝ) * dist x.val y.val
    simp only [dist_eq_norm]
    have hx := (mem x.val).mp x.property
    have hy := (mem y.val).mp y.property
    have heq : F x.val - F y.val = -R (Q x.val x.val - Q y.val y.val) := by
      dsimp only [F]
      rw [← map_sub, ← map_neg]
      congr 1
      abel
    calc
      ‖F x.val - F y.val‖ = ‖R (Q x.val x.val - Q y.val y.val)‖ := by
        rw [heq, norm_neg]
      _ ≤ ‖R‖ * ‖Q x.val x.val - Q y.val y.val‖ := R.le_opNorm _
      _ ≤ ‖R‖ * (‖Q (x.val - y.val) x.val‖ + ‖Q y.val (x.val - y.val)‖) := by
        rw [hd]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg R)
      _ ≤ ‖R‖ * (‖x.val - y.val‖ * (‖E‖ * ‖x.val‖) +
          ‖y.val‖ * (‖E‖ * ‖x.val - y.val‖)) :=
        mul_le_mul_of_nonneg_left (add_le_add (hQ _ _) (hQ _ _)) (norm_nonneg R)
      _ ≤ ‖R‖ * (‖x.val - y.val‖ * (‖E‖ * ρ) +
          ρ * (‖E‖ * ‖x.val - y.val‖)) := by gcongr
      _ = (K : ℝ) * ‖x.val - y.val‖ := by
        change ‖R‖ * (‖x.val - y.val‖ * (‖E‖ * (2 * ‖R‖ * ‖C‖)) +
          (2 * ‖R‖ * ‖C‖) * (‖E‖ * ‖x.val - y.val‖)) =
          (4 * ‖R‖ ^ 2 * ‖E‖ * ‖C‖) * ‖x.val - y.val‖
        ring
  have h0 : (0 : M →L[ℂ] N) ∈ s := (mem _).mpr (by simpa only [norm_zero] using hρ)
  have hc : IsComplete s := Metric.isClosed_closedBall.isComplete
  obtain ⟨X, hXs, hfix, _⟩ :=
    ContractingWith.exists_fixedPoint' hc hball hcon h0 (edist_ne_top _ _)
  have h := hR (C - Q X X)
  change (F X).comp A - D.comp (F X) = C - Q X X at h
  change F X = X at hfix
  rw [hfix] at h
  exact ⟨X, (mem X).mp hXs, h⟩

theorem invariant_of_summable_riccati_corrections [Nontrivial M] [Nontrivial N]
    (e : H ≃L[ℂ] (M × N)) (T : H →L[ℂ] H)
    (A : M →L[ℂ] M) (E : N →L[ℂ] M) (C : M →L[ℂ] N) (D : N →L[ℂ] N)
    (hT : ∀ z : H, e (T z) =
      (A (e z).1 + E (e z).2, C (e z).1 + D (e z).2))
    (X : ℕ → M →L[ℂ] N) (habs : Summable fun n => ‖X n‖)
    (h0 : (X 0).comp A - D.comp (X 0) = C)
    (hstep : ∀ n : ℕ, (X (n+1)).comp A - D.comp (X (n+1)) =
      -(∑' k : {p : ℕ × ℕ // p.1 + p.2 = n},
        (X k.val.1).comp (E.comp (X k.val.2)))) :
    ∃ K : Submodule ℂ H, IsClosed (K : Set H) ∧ K ≠ ⊥ ∧ K ≠ ⊤ ∧
      ∀ z ∈ K, T z ∈ K :=
  invariant_of_riccati_solution e T A E C D hT (∑' n, X n)
    (riccati_solution_of_summable_corrections A E C D X habs h0 hstep)

end RiccatiGraph
```
