REPORT:

Neither `answer_P` nor `answer_notP` is proved. **The sparse-test reduction is Lean-checked:** for a finite \(b\)-doubling set, linearly many tested distances suffice to certify an arbitrary nonlinear chart, with distortion loss at most \(5/3\). Feasibility on those tests is exactly a rank-constrained positive-semidefinite matrix problem. What remains unresolved is whether the feasible rank is uniformly bounded at some distortion depending only on \(b\).

**Compiled results.** Turns 4 and 8 contain the complete, `sorry`-free Lean proofs of these two principal statements, respectively:

```lean
theorem finite_sparse_tests {S : Set RealL2} [Fintype S] {b : ℕ} (hb : DoublingAtMost S b)
    (T : ℝ) (hT : 1 ≤ T) (n : ℕ) (hn : 64*(T+1)+8 < (2:ℝ)^n) :
    ∃ test : S → Finset S, (∀ x, (test x).card ≤ b^n) ∧
      ∀ (Y : Type u) [PseudoMetricSpace Y] (f : S → Y),
        (∀ x, ∀ y ∈ test x, dist x y ≤ dist (f x) (f y) ∧
          dist (f x) (f y) ≤ T * dist x y) →
        ∀ x y, (3/4:ℝ)*dist x y ≤ dist (f x) (f y) ∧
          dist (f x) (f y) ≤ (5/4:ℝ)*T*dist x y
```

```lean
def gap {X : Type*} (G : Matrix X X ℝ) (x y : X) : ℝ :=
  G x x + G y y - G x y - G y x

theorem sparse_psd_iff {X : Type*} [Fintype X] [PseudoMetricSpace X]
    (E : X → Finset X) (k : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    (∃ j ≤ k, ∃ f : X → EuclideanSpace ℝ (Fin j), ∀ x, ∀ y ∈ E x,
      dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ T * dist x y) ↔
    ∃ G : Matrix X X ℝ, G.PosSemidef ∧ G.rank ≤ k ∧ ∀ x, ∀ y ∈ E x,
      dist x y ^ 2 ≤ gap G x y ∧ gap G x y ≤ (T * dist x y)^2
```

The test count is at most \(|S|b^n\), **including parent edges**. Put \(L=16(T+1)\), \(R=2L+4\). Take nested \(r_i\)-separated nets with \(r_{i+1}=2r_i\), starting with all of \(S\), and parents at distance at most \(2r_i\). A parent belongs to the child's level, so the parent edge is already a same-level test. Charge each same-level pair of length at most \(Rr_i\) to its earlier-disappearing endpoint \(x\), breaking ties arbitrarily. At \(x\)'s last level \(h\), all charged neighbors still belong to the net and lie within \(Rr_h\) of \(x\). They are \(r_h\)-separated. Since \(2R<2^n\), iterated doubling covers them with \(b^n\) open balls of radius \(r_h/2\), each containing at most one.

For a demand of length \(d>0\), choose \(Lr_i\le d<2Lr_i\). Each endpoint's route to its level-\(i\) ancestor has length at most \(2r_i\), and image length at most \(2Tr_i\). The ancestors are at distance at most \(d+4r_i<Rr_i\), so their pair is tested. Triangle inequalities now bound the image demand below by \(d-4(T+1)r_i\ge 3d/4\) and above by \(T(d+8r_i)\le 5Td/4\). Thus the formal embedding parameters are \(a=3/4\) and \(D=5T/3\).

For the matrix equivalence, the forward implication puts the **output** coordinates in the columns of \(B\) and takes \(G=B^\mathsf{T}B\). Conversely, the spectral theorem factors a feasible \(G\) in this form. Its column realization lies in a Euclidean subspace of dimension \(\operatorname{rank}B=\operatorname{rank}G\); orthonormal coordinates on that subspace preserve every squared distance `gap G x y`. No projection or linearity assumption on the input chart is involved.

**An exact-rank obstruction, and its limit.** The following grid argument is mathematical, not a claimed compiled theorem. Take orthonormal \(u,v,w_0,\ldots,w_{m-1}\) in `RealL2` and put
\[
 P_{ij}=iu+jv+\tfrac12\left(\sum_{t<i}w_t+\sum_{t<j}w_t\right),
 \qquad 0\le i,j\le m .
\]
Test the six distances in each elementary square. These pairs also occur in the Turn 4 construction: its initial \(Lr_0=1\) on this grid, and each cell distance is at most \(\sqrt3<2<Rr_0\).

All four squared side lengths are \(5/4\); the squared diagonals are \(5/2\pm2q_{ij}\), where \(q_{ij}=\mathbf1_{i=j}/4\). In any exact Euclidean realization of a cell \(a,b,c,d\) with \(a,d\) opposite, the sum of squared sides minus the sum of squared diagonals equals \(\|(b-a)-(d-c)\|^2\). It vanishes. Hence horizontal increments agree up each column of cells and vertical increments agree across each row. Write the resulting vectors as \(H_i,V_j\). Polarization at \(a\) gives \(\langle H_i,V_j\rangle=q_{ij}\). Taking inner products of any linear relation among the \(H_i\) with each \(V_j\) shows that all coefficients vanish. Thus even these sparse exact tests require rank at least \(m\).

Nevertheless **every one of these grids embeds in the plane with distortion at most \(\sqrt{3/2}\)**. Project to \((i,j)\). For an index displacement \((s,t)\), the discarded component has squared norm at most
\[
 \tfrac14(\sqrt{|s|}+\sqrt{|t|})^2
 \le \tfrac12(|s|+|t|)\le\tfrac12(s^2+t^2).
\]
The retained squared norm is \(s^2+t^2\). This also gives a uniform doubling bound of \(64\): project an \(r\)-ball into a square of side \(2r\), divide it into \(8\times8\) squares, and choose one source representative per occupied square. Each piece has source diameter at most \(\sqrt{3/2}\sqrt2\,r/4<r/2\).

Turn 9's Lean grid proof did not compile: `simp` produced `b - a - (d - c) = 0` where `b - a = d - c` was required. The indicated repair is `have hh : b-a = d-c := sub_eq_zero.mp (by simpa using hz)`; it was not rerun. The grid therefore supplies an informal obstruction at \(T=1\), not a negative answer. The sparse PSD system is an exact finite feasibility test, but its linear constraint count alone gives no uniform rank bound, and this grid’s rank obstruction disappears at a fixed distortion.
