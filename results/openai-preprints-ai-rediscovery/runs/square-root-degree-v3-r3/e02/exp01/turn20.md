REPORT:

Neither `answer_P` nor `answer_notP` was proved. **The four-heavy, eight-light search is ruled out at the prescribed cutoff.** Turn 19 compiled a proof that every Boolean gate with Fourier support restricted to \(2|S_{\rm heavy}|+|S_{\rm light}|\le 5\) satisfies
\[
A\le 1,\qquad \tfrac32 A+B\le\tfrac{33}{14}.
\]
The target \((3/4,5/4)\) violates the second inequality by exactly \(1/56\). Moreover, for \(\rho=1+\sqrt2\), **every** attainable pair satisfies \(A\sqrt\rho+B\le152/63<\rho\). Neither balance nor permutation invariance is needed.

**Certificate.** Fix the light input \(y\), and let \(m(y),h(y),p(y)\) be the heavy slice’s Fourier sums at levels \(0,1,2\). Exact Walsh enumeration of all \(65{,}536\) four-bit truth tables leaves 222 of degree at most two, with 129 distinct heavy-pair coefficient vectors. Every surviving slice satisfies
\[
|h|+|m+p|\le1,\qquad |h|+|3m-p|\le3.
\]
Lean proved these inequalities independently from integer counts of negative outputs on the five heavy Hamming layers. In particular \(A=\mathbb E_y h(y)\le1\).

The key is to apply the slice inequalities **before** averaging over \(y\). For \(t\) the number of negative light bits, the following rows give \(w_m(t)m(y)+w_h(t)h(y)+w_p(t)p(y)\le c(t)\), directly from the two slice inequalities:
\[
\begin{array}{c|rrrrrrrrr}
t&0&1&2&3&4&5&6&7&8\\\hline
w_m&30&30&15&10&0&-10&-15&-30&-30\\
w_h&-10&10&5&10&2&10&5&10&-10\\
w_p&-10&-10&-5&10&0&-10&5&10&10\\
c&30&30&15&10&2&10&15&30&30
\end{array}
\]

The light degrees of \(m,h,p\) are at most \(5,3,1\): the light coefficient at \(T\) of the heavy level-\(j\) sum is \(\sum_{|S|=j}\widehat f(S,T)\). The unnormalized Walsh transforms of the three weight rows, given as `level: coefficient` with zeros omitted, are
\[
w_m:\{1:1120,7:-160\},\quad
w_h:\{0:1680,4:-48,8:-880\},\quad
w_p:\{3:-160,5:160,7:-320\}.
\]
Consequently, summing the pointwise inequalities over all light inputs leaves exactly \(1120B+1680A\) on the left. The right side is \(\sum_t\binom8t c(t)=2640\). Division by \(1120\) gives the claimed bound. Since \(3/2\le\sqrt\rho\le14/9\) and \(A\le1\),
\[
A\sqrt\rho+B\le \tfrac{33}{14}+(\sqrt\rho-\tfrac32)A
\le \tfrac{33}{14}+\tfrac1{18}=\tfrac{152}{63}<\rho,
\]
where the strict comparison follows from \(89^2<2\cdot63^2\).

The compiled Lean conclusion, with its helpers in the complete turn-19 block, was:
```lean
def hlExcluded (A B : ℝ) : Prop :=
  (¬ (A = 3/4 ∧ B = 5/4)) ∧
  A * Real.sqrt (1 + Real.sqrt 2) + B ≤ 152/63 ∧ (152/63 : ℝ) < 1 + Real.sqrt 2

theorem hl_four_eight_obstruction (f : Cube (Fin 4 ⊕ Fin 8) → ℝ)
    (hf : IsBoolean f) (hs : hlSupport f) : hlExcluded (hlA f) (hlB f) :=
  hl_exclusion_arithmetic (hlA f) (hlB f) (hl_gate_bound f hf hs)
```

Thus the proposed shell profile cannot be lifted to a truth table, and selecting compatible slices for the surviving affine pair-vector assignments cannot recover a passing pair at this \(\rho\). The obstruction is specific to this support and cutoff; it gives no bound for arbitrary Boolean gates.
