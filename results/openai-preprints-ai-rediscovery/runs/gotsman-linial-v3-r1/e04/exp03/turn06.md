REPORT:

Neither `answer_P` nor `answer_notP` is proved. **The bound with \(C=1\) was verified in Lean for every signed \(2\times2\) rank-one pencil, including singular inputs, and for arbitrary degree under a monotone-root hypothesis.** For signed pencils of arbitrary matrix size, the bound follows on paper; the matrix comparison step was not formalized. There is also an obstruction to extending this proof to all quadratics by choosing a better coordinate orientation.

**Verified Lean results.** The complete proof text is the turn-5 block, which compiled without `sorry` (exit 0). Its unconditional pencil theorem is:

```lean
theorem rankOnePencilTwo {n : ℕ} (e : Cube n) (a b c : ℝ) (u w : Fin n → ℝ) :
    averageSensitivity (fun x => thresholdSign
      (symmTwo (entry e a (fun j => (u j)^2) x)
        (entry e b (fun j => u j * w j) x)
        (entry e c (fun j => (w j)^2) x)).det) ≤ 2 * Real.sqrt n := by
  simp_rw [symmTwo_det]
  apply symmTwoBound e (entry e a (fun j => (u j)^2))
    (entry e b (fun j => u j * w j)) (entry e c (fun j => (w j)^2))
  intro x i hi
  dsimp only
  rw [entry_step e a _ x i hi, entry_step e c _ x i hi, entry_step e b _ x i hi]
  exact ⟨by positivity, by positivity, le_of_eq (by ring)⟩
```

The reusable lemma `monotoneLabel` bounds \(I(f)\) by \(L\sqrt n\) whenever an integer label \(0\le g\le L\) is nondecreasing in one cube orientation and changes on every sensitive edge. To see the normalization, let \(s_i(x)=1\) at the upper endpoint and \(-1\) at the lower. The sensitive-edge indicator is at most \(s_i(x)(g(x)-g(x^{\oplus i}))\). Pairing endpoints and using \(\mathbb E s_i=0\) gives
\[
I(f)\le\mathbb E\!\left[(2g(X)-L)\sum_i s_i(X)\right]
\le L\,\mathbb E\left|\sum_i s_i(X)\right|\le L\sqrt n,
\]
since the oriented signs are independent with mean zero and variance one.

`rootSliceBound` verifies a precise extension: if \(p(x+tu)=c_x\prod_{j=1}^d(t-r_j(x))\), the \(c_x\) have a common nonzero sign, and the roots can be indexed so that every \(r_j\) is nondecreasing in the same cube orientation, then \(I(\operatorname{sgn}p)\le d\sqrt n\). Zero and repeated roots are allowed.

**Arbitrary-size pencils, on paper.** Orient each upward edge so that its matrix decreases by \(2v_iv_i^\mathsf T\). Let \(a,b\) count the negative and nonpositive eigenvalues, respectively. Both counts are nondecreasing: each is the maximum dimension of a subspace on which the quadratic form is respectively negative definite or nonpositive, and decreasing the form preserves either property. The dimension characterization follows from the spectral theorem: the corresponding eigenspace sum attains the count, and any larger subspace intersects its orthogonal complement nontrivially.

The single label
\[
g=\min\{b,\,2\lfloor(a+1)/2\rfloor\}
\]
is nondecreasing and lies in \([0,d]\). When \(a=b\), it equals \(a\); when \(a<b\), it is even. Thus \(g\) is odd exactly when the determinant is negative, including the convention that a singular determinant has positive threshold sign. `monotoneLabel` gives \(d\sqrt n\), not \(2d\sqrt n\). The compiled `determinantBound` assumes the edgewise eigenvalue comparison rather than deriving it in arbitrary dimension. The compiled rational tie example has determinant \(s(1+t)\): the edge from \((-1,-1)\) to \((-1,1)\) is sensitive although its first endpoint is singular.

**Obstruction for general \(P\), on paper.** Take \(m=2k+1\) and \(p=\sum_{j=1}^m x_{2j-1}x_{2j}\). In **every** orientation there is an increasing path with \(m+1\) sensitive edges. Start at the bottom vertex. Let \(s\) be the majority sign among the pair products, occurring \(r\ge k+1\) times. Flip one coordinate in each of \(r-k-1\) majority pairs. This changes \(p\) from \((2r-m)s\) to \(s\), leaving \(k+1\) untouched majority pairs. In each untouched pair, flip its two coordinates successively. These are upward moves, and each pair takes \(p\) from \(s\) to \(-s\) and back. All \(2(k+1)=m+1\) moves are sensitive.

Consequently any monotone integer label detecting every sensitive edge needs \(L\ge m+1\), despite the polynomial having degree two. This rules out a universal \(L=O(d)\) label argument, **not** the conjectured influence bound: a bit is sensitive exactly when the other \(2k\) independent pair products sum to zero, so the actual influence is \(2m\binom{2k}{k}/4^k=O(\sqrt m)\).
