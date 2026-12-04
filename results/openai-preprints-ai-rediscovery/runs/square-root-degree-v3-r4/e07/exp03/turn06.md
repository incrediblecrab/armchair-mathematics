REPORT:

**Every one of the 1,024 tie rules is ruled out, even under XOR recodings that mix all 18 coordinates.** The exact minimum recoded degree is **12 for 512 rules** and **15 for the other 512**. Every recoding satisfies \(|L|<\sqrt d\). This closes the proposed counterexample search, not the unrestricted question: I have no Lean proof of `answer_P` or `answer_notP`.

**Explicit flat witness.** On the slice where the sixth bit is zero, let \(A\subseteq\mathbb F_2^5\) be the inputs where \(h=-1\). It consists of the six vectors of weight at least four and an arbitrary subset \(D\) of the ten weight-three vectors. Antipodality determines the other slice. The even Walsh masks vanish; the odd masks are parametrized by \(m(s)=(s,1+\sum_i s_i)\). Pairing each input with its antipode gives
\[
32\widehat h(m(s))
=32\,\mathbf1_{s=0}-2|A|+4N_s,\qquad
N_s=\#\{x\in A:s\cdot x=1\}.
\]

If \(|A|\) is odd, the right side is \(2\bmod 4\) for every \(s\). Thus the entire odd-mask **5-flat** is supported. If \(|A|=2k\), put \(v=\bigoplus_{x\in A}x\). Dividing the right side by four gives an integer congruent to \(s\cdot v-k\bmod 2\). Moreover \(v\ne0\): the six heavy vectors have total weight \(5\cdot4+5=25\), and the even number of vectors in \(D\) adds even total weight. So an explicit supported **4-flat** is
\[
\{m(s):s\cdot v\ne k\bmod 2\}.
\]

For \(F=\mathrm{Maj}_3(h,h,h)\), the product of three copies of the displayed flat is supported: all three masks are nonzero, so only the \(-h_1h_2h_3/2\) term contributes, and its coefficient is nonzero. An invertible XOR recoding preserves affine dimension. A \(q\)-flat projects surjectively onto some \(q\) pivot coordinates, so it contains a mask with ones on all those coordinates. This proves the degree lower bounds of 15 and 12, respectively.

**The lower bounds are attained.** In the odd case the original six-bit masks already have weight at most five. In the even case write \(q_s=32\widehat h(m(s))/4\). Parseval gives \(\sum_s q_s^2=64\). Exactly sixteen \(q_s\) are odd by the witness formula, leaving room for at most twelve nonzero even \(q_s\), each costing at least four. Thus there are at least four holes in the odd-mask hyperplane. Pick two, \(a,b\). Map the even-parity subspace isomorphically to \(\{y:y_0+y_1=0\}\), sending \(a+b\) to \(000011_2\); extend linearly by sending \(a\) to \(111110_2\). Then \(b\) maps to \(111101_2\). These are the only two masks of weight above four in the target coset \(y_0+y_1=1\), and both are holes. Applying this recoding in each block gives degree at most 12. The exhaustive integer Walsh computation independently found the even-case hole counts \(9,10,11,12,16\) with multiplicities \(90,126,180,110,6\).

Finally, no optimization of \(L\) in these bases is needed. For every Boolean function on 18 bits, including every recoding,
\[
|L|=\left|\mathbb E\!\left[f(X)\sum_i X_i\right]\right|
\le \mathbb E\left|\sum_i X_i\right|
=\frac{18\binom{18}{9}}{2^{18}}
=\frac{875160}{262144}<\sqrt{12}.
\]

**Lean status.** The accepted turn-5 declarations include `XorFlat.maximal_support`, the following degree consequence, `singleton_le_walk`, `score_walk`, `walk18`, `walk18_finish`, and `XorFlat.Five.tie_witness`. Their proof text is in turn 5; the degree consequence is:

```lean
theorem flat_degree {G ι : Type*} [AddCommGroup G] [Fintype G] [Fintype ι]
    (f : Cube ι → ℝ) (o : ι → ZMod 2) (T : G →+ (ι → ZMod 2))
    (hT : Function.Injective T) (h : ∀ a, fourierCoeff f (mask (o + T a)) ≠ 0) :
    Fintype.card G ≤ 2 ^ fourierDegree f := by
  classical
  obtain ⟨a, ha⟩ := maximal_support o T hT
  have hd : (mask (o + T a)).card ≤ fourierDegree f :=
    Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h a⟩)
  exact ha.trans (Nat.pow_le_pow_right (by decide) hd)
```

The full submission did **not** compile: `flat18_barrier` and `recoded_product_barrier` hit Lean’s recursion-depth limit. The latter also assumed the Fourier product-support implication rather than proving it for the concrete recoded truth table. The family exclusion above is therefore an exact mathematical result with checked components, not an end-to-end Lean theorem.
