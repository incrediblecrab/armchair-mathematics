REPORT:

Neither `answer_P` nor `answer_notP` was proved. The proposed tensor intersection does work: **finite compressed witnesses are closed under addition, and for the matrix-quadratic test family it suffices to construct witnesses on extreme rays.** This is an exact reduction, not a limit of pencils.

**Sum construction.** `Problem.FibreSum.CWWitness.add` compiled without `sorry` in turns 2 and 19. For witnesses with auxiliary index sets \(A,B\) and row index sets \(R,D\), the sum witness has auxiliary index \(A\times B\) and row index \((B\times R)\sqcup(A\times D)\). Its space consists of arrays \(w_{ab}\) whose fixed-\(b\) slices belong to the first witness space and whose fixed-\(a\) slices belong to the second. The stacked map's squared norm is the sum of the energies on these slices. Applying each witness bound and summing gives the compressed \(Q_1(x)+Q_2(x)\) bound.

For attainment, fix \(x\) and a unit \(y\). Choose attaining unit vectors \(u,v\) separately for the two witnesses. Set \(w_{ab}=u_a v_b y\). Its slices are scalar multiples of the original attaining vectors, so \(w\) belongs to the intersection. Its auxiliary vector has squared norm \((\sum_a u_a^2)(\sum_b v_b^2)=1\), and its energy is exactly
\[
  \Big(\sum_b v_b^2\Big)y^\top Q_1(x)y+
  \Big(\sum_a u_a^2\Big)y^\top Q_2(x)y
  =y^\top(Q_1(x)+Q_2(x))y.
\]
No whole-fibre equality was assumed.

**Schur pencil.** `CWWitness.schur_spectrahedral` compiled without `sorry` in turn 18. Given a witness for \(Q\), it proves `Problem.IsSpectrahedral` for the set defined by
\[
  s\ge0,\qquad Y\succeq0,\qquad sY-Q(x)\succeq0
\]
for symmetric inputs, including after linear substitution for \(s,Y,x\). The extra condition \(Y\succeq0\) is retained at \(s=0\). The proof tests the witness inequality on an attaining tensor for each unit \(y\) to reflect the threshold, then uses a Schur quadratic form to construct the pencil. `CWWitness.ofEmbedding` in turn 19 supplies the interface from an injective compression map with the bound and attainment properties to this witness. It does **not** reprove those properties from an arbitrary representing pencil.

**Extreme-ray reduction.** Write \(H_{ijab}\) for the coefficients, symmetric separately in \(i,j\) and \(a,b\), and \(Q_H(x)_{ab}=\sum_{ij}x_iH_{ijab}x_j\). The cone `cwCoeffCone I J` imposes \(y^\top Q_H(x)y\ge0\) for all \(x,y\). Turn 19 proved that \(\tau(H)=\sum_{i,a}H_{iiaa}\) is strictly positive on its nonzero elements. Indeed, all diagonal terms are nonnegative. If their sum vanishes, each scalar PSD form \(Q_H(\cdot)_{aa}\) has zero diagonal and vanishes. Then each PSD matrix \(Q_H(x)\) has zero diagonal and vanishes. Polarizing in \(x\) gives \(H=0\).

Consequently the trace-one base is compact: it is the image of the cone's intersection with the unit sphere under \(H\mapsto H/\tau(H)\). `cwCompact_extreme_hull` proves membership in the **ordinary convex hull** of its extreme points. The proof splits a nonextreme point at the two endpoints of a chord; the space of two-sided feasible directions has strictly smaller dimension at both endpoints. Thus the decomposition terminates. Addition and nonnegative scaling of witnesses now give the following theorem, compiled in turn 19:

```lean
theorem cwCoeff_extreme_iff (I J : Type) [Fintype I] [Fintype J] :
    (∀ H ∈ cwCoeffCone I J, HasCW (cwEval H)) ↔
      (∀ H ∈ ({H ∈ cwCoeffCone I J | cwTrace H = 1} : Set (cwCoeff I J)).extremePoints ℝ,
        HasCW (cwEval H)) := by
  constructor
  · intro hall H hH
    exact hall H hH.1.1
  · intro hext
    let S : Set (cwCoeff I J) := {H | HasCW (cwEval H)}
    let τ : cwCoeff I J →L[ℝ] ℝ :=
      ⟨cwTrace, (cwTrace (I := I) (J := J)).continuous_of_finiteDimensional⟩
    have h0 : (0 : cwCoeff I J) ∈ S := by
      change HasCW (cwEval (0 : cwCoeff I J))
      rw [map_zero]
      exact hasCW_zero
    have hs (c : ℝ) (hc : 0 ≤ c) (H : cwCoeff I J) (h : H ∈ S) : c • H ∈ S := by
      change HasCW (cwEval (c • H))
      rw [map_smul]
      exact hasCW_scale c hc h
    have hconv : Convex ℝ S := by
      intro H hH G hG a b ha hb _
      change HasCW (cwEval (a • H + b • G))
      rw [map_add]
      exact hasCW_add (hs a ha H hH) (hs b hb G hG)
    have hinc := cwTraceBase_reduction (cwCoeffCone I J) S τ (cwCoeffCone_closed I J)
      (cwCoeffCone_convex I J) (fun c hc _ h => cwCoeffCone_scale c hc.le h)
      (fun H hH hn => cwTrace_positive H hH hn) h0 hconv
      (fun c hc H h => hs c hc.le H h) (fun {H} hH => hext H hH)
    exact fun H hH => hinc hH
```

**Proof sources and remaining gap.** Turn 19 contains the full sum, embedding, scaling, and extreme-ray proofs. Turn 18 contains the Schur proof; its nonoverlapping portion begins at `theorem cwQ_scale`. Both blocks exited successfully, but no transitive axiom audit was run. The reduction needs no uniform bound on witness size and no closedness of the set of witnessed coefficients. It leaves a concrete unresolved question: does every extreme ray of this coefficient cone admit a finite compressed witness? No missing witness or all-sizes obstruction was established, and even a positive answer for this family would not cover arbitrary hyperbolic \(p\).
