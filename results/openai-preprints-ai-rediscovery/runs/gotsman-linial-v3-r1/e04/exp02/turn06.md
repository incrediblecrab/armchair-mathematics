REPORT:

Neither `answer_P` nor `answer_notP` is proved. The finite cascade identity holds. The strongest obstruction I found is that **forcing a block to vanish on parity slices cannot create a large amplification ratio unless a lower-degree block already has a larger ratio**. I also obtained a sharp classification on paper of blocks whose nonzero mass is less than \(5/4\) times the minimum possible.

Write \(g(x)\in\{-1,0,1\}\) for the ternary sign of \(q(x)\), retaining zero, and let \(\rho=\Pr[g\ne0]>0\). The score tested was
\[
B=\frac12\sum_i\mathbb E|g(X)-g(X^{\oplus i})|,
\qquad R=\frac{B}{d\sqrt{b\rho}}.
\]
This \(B\) is exactly the average of the two tie-convention influences: an opposite-nonzero edge costs \(1\), a zero/nonzero edge costs \(1/2\), and every other edge costs \(0\).

**Finite cascade.** Put \(z=1-\rho\). With a fair suffix, a flip in the first block contributes exactly its cost in \(B\); a flip in the suffix matters precisely when the first block is zero. Thus \(I_{k+1}=B+zI_k\), with \(I_0=1\) for the final fair bit. For an unbalanced block, independently negate each copy by a fair sign chosen as a **coefficient**, not an input. Conditional on either fallback value, averaging the current coefficient sign averages the two tie conventions. The same recurrence therefore holds in expectation, and some deterministic coefficient choice attains at least
\[
B\frac{1-z^k}{\rho}+z^k.
\]
To realize the rule as a polynomial, let \(\delta=\min_{q(x)\ne0}|q(x)|\) and \(M=\max(1,\max_x|q(x)|)\). Use coefficients \(\epsilon_j\lambda^j\), starting at \(j=0\), and coefficient \(\lambda^k\) on the final bit, with \(M\lambda/(1-\lambda)<\delta\) and \(0<\lambda<1\). The entire tail after the first nonzero block \(j\) has magnitude less than \(\lambda^j\delta\). This preserves degree and multilinearity.

Taking \(k=\lceil1/\rho\rceil\) gives \(z^k\le e^{-1}\) and \(kb+1\le3b/\rho\). Consequently `P` with constant \(C\) implies
\[
B\le \frac{\sqrt3}{1-e^{-1}}\,C d\sqrt{b\rho}.
\]
Conversely, a uniform bound \(R\le K\) implies `P` **with constant \(K\)**: add a sufficiently small positive constant to the polynomial so that every negative value stays negative. This preserves the prescribed threshold at every vertex, removes all zeros, and makes \(B=I(f)\) and \(\rho=1\).

The verified Lean text for the one-step conclusion in turn 1 was `lxInf (lxFlip a b) (lxJoin q t) = lxB a q + lxZero q * lxInf b t`, under `hf : lxFair t` (`lxJoin_inf`). The compiled recurrence solution was:

```lean
theorem lxFiniteCascade (I : ℕ → ℝ) (B z : ℝ) (h0 : I 0 = 1)
    (hs : ∀ k, I (k+1) = B + z * I k) (hz : z ≠ 1) (k : ℕ) :
    I k = B * (1-z^k)/(1-z) + z^k := by
  have hn : 1-z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    rw [hs, ih, pow_succ]
    field_simp
    <;> ring
```

**Why the prescribed parity search cannot produce amplification by itself.** Suppose \(q\) is supported inside an affine parity subspace \(H\) of codimension \(r\ge1\). Let \(U\) be the span of its check masks, \(s\) the number of coordinates touched by \(U\), and \(h=2^{-r}\). For every \(u\in U\), multiplication by its Walsh character takes \(q\) to \(q\) or \(-q\): the character is constant on \(H\), and \(q=0\) elsewhere. Hence every occupied Walsh mask belongs to a wholly occupied coset \(v+U\). On that coset each touched coordinate appears half the time, and the untouched coordinates are fixed. If \(t\) is the maximum number of untouched coordinates in an occupied mask, averaging mask weights in a coset attaining \(t\) gives
\[
s/2+t\le d.
\]
Fixing the touched coordinates therefore leaves a polynomial of degree at most \(t<d\).

Each touched-coordinate flip exits \(H\) from \(H\), so its contribution to \(B\) is exactly \(\rho\). For the untouched coordinates, average over the slices in \(H\). Their mean nonzero density is \(m=\rho/h\). If the slices satisfy the sparse bound with constant \(K\ge1\), concavity of square root gives
\[
 B\le s\rho+hKt\sqrt{(b-s)m}
   =h\sqrt m\bigl(s\sqrt m+Kt\sqrt{b-s}\bigr).
\]
For \(b\ge4\), \(s\sqrt m\le Ks\sqrt b/2\). The degree budget now gives
\[
 R\le \sqrt h\,K.
\]
In particular, if the original block has \(R>1\), taking \(K\) to be the maximum of \(1\) and the residual slice ratios shows that some lower-degree slice has ratio at least \(R/\sqrt h\). Constant or zero slices contribute no flux.

For degree two the residual slices are affine. Their ternary signs are unate, including at ties. For any such \(g\), orient each coordinate by \(o_i\in\{-1,1\}\) toward increasing \(g\). Pairing endpoints gives \(B=\mathbb E[g(X)\sum_i o_iX_i]\); Cauchy–Schwarz and coordinate orthogonality give \(B\le\sqrt{\rho b}\). Thus every parity-supported quadratic block with \(b\ge4\) has \(R\le2^{-r/2}\).

The compiled Lean components were `lxOrbit_degree_budget` and `lxParity_descent` in turn 3, and `lxSparse_unate` in turn 4. Their exact main conclusions were, respectively:

```lean
Fintype.card ι + 2*t ≤ 2*d

B ≤ Real.sqrt h * K * d * Real.sqrt (b*ρ)

((∑ i : Fin n, ∑ x : Cube n, |g x - g (flipAt i x)|) / 2)^2 ≤
  (∑ x : Cube n, (g x)^2) * ((Fintype.card (Cube n) : ℝ) * n)
```

The Walsh-coset identification and its application to `MvPolynomial` were arguments on paper, not compiled Lean declarations.

**Exact search.** Up to translations and coordinate permutations of the prescribed parity constraints, I tested nontrivial check spaces, retained all Walsh cosets of maximum weight at most three, and enumerated primitive integer coefficient vectors of \(\ell_1\)-norm at most four in that basis, modulo overall sign. For \(N=2^b\), nonzero count \(m_0\), and undirected-edge sum \(A=\sum_{\{x,y\}}|g(x)-g(y)|\), the exact comparison was \(R^2=A^2/(Nbd^2m_0)\), using actual degree \(d\).

| Bits \(b\) | Vectors tested | Maximum \(R^2\) |
|---:|---:|---:|
| 4 | 4,526 | \(1/2\) |
| 5 | 24,669 | \(2/5\) |
| 6 | 81,315 | \(1/3\) |

In each dimension \(q=(x_1+x_2)/2\) attains the maximum: \(\rho=1/2\), \(B=1\), \(d=1\). These are maxima only for the stated search.

**Sharp obstruction near minimum support, on paper.** If \(q\) has actual degree \(d\ge1\) and \(\rho<(5/4)2^{-d}\), then in fact \(\rho=2^{-d}\). More precisely, after choosing a degree-\(d\) Walsh monomial with coordinate set \(S\) and coefficient \(c\ne0\), the function on the cube is
\[
q(x,y)=c\prod_{i\in S}(x_i+a_i(y)),
\]
where \(y\) denotes the coordinates outside \(S\), and each \(a_i\) is a constant sign or a signed single coordinate of \(y\).

1. On every \(y\)-fiber, the top Walsh coefficient in \(x\) remains \(c\), so its nonzero count \(k_y\) is at least one. This also proves the general minimum-support bound: any nonzero polynomial of degree at most \(d\) is supported on at least \(2^{b-d}\) points, by applying the argument at its actual degree.
2. Let \(a_i(y)\) be the \(S\setminus\{i\}\) Walsh coefficient on the fiber divided by \(c\). It is affine in \(y\) by the total-degree bound. On a singleton fiber with supported point \(w\), the coefficient ratio is \(\chi_{S\setminus\{i\}}(w)/\chi_S(w)=w_i\). Since \(\mathbb E k_y<5/4\), fewer than a quarter of fibers are nonsingletons.
3. An affine form with two nonzero coefficients \(v,w\) fails to be a sign on at least a quarter of inputs: fixing the other coordinates, the alternating sum of the four squares \((u\pm v\pm w)^2\) is \(8vw\ne0\), so the four squares cannot all equal one. An affine form with at most one live coefficient that fails anywhere fails on at least half the inputs. Thus each \(a_i\) is sign-valued everywhere and is a constant sign or signed coordinate.
4. The displayed product defines a model of degree at most \(d\) after multilinearization. It has one supported point per fiber and agrees with \(q\) on singleton fibers, including the value \(2^dc\chi_S(w)\). On a fiber of weight \(k_y\ge2\), their difference has weight at most \(k_y+1\le3(k_y-1)\). The total difference therefore has weight less than \((3/4)2^{b-d}\), below the minimum for a nonzero degree-at-most-\(d\) function. The model equals \(q\).
5. If the selectors use \(u\) distinct outside coordinates, exactly \(d+u\) directions leave the support whenever flipped from a supported point; the rest do nothing. Hence \(B=(d+u)\rho\) and \(R^2=(d+u)^2/(bd^2 2^d)\le4/(b2^d)\). The gap endpoint is sharp: \(1+x_1+x_2+x_3\) is nonzero on \(5/8\) of inputs, and multiplying by \(d-1\) factors \(1+x_j\) on fresh bits gives density \((5/4)2^{-d}\).

The turn-5 Lean block **did not compile**: the final `omega` calls in `lxGap_selector` and `lxGap_round` treated the cast and iterated cast of `Fintype.card Y` as unrelated quantities. The support-gap classification is therefore not a verified theorem here. The parity-slice and near-minimum constructions do not yield a growing ratio; what remains uncontrolled is \(R\) for unrestricted blocks outside those obstructions.
