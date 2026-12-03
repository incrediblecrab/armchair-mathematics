REPORT:

**Neither `answer_P` nor `answer_notP` was proved.** The marked-link argument gives the following partial bound: for fixed \(r\ge4\), along every sequence of nonempty \(D\)-regular \(K_r\)-free graphs with \(D\to\infty\), a uniform independent set \(I\) satisfies
\[
\liminf_{D\to\infty}
\frac{D\,\mathbb E|I|}{n}\frac{\log\log D}{\log D}
\;\ge\;\frac1{r-3}.
\]
This is a mathematical consequence of the counting and entropy estimates below, not an end-to-end Lean theorem. It bounds \(\alpha(G)\) as well, but loses a factor of \(\log\log D\) against the target.

**The exposed-link law.** Put \(b=D\mathbb E|I|/n\) and \(k=D\alpha(G)/n\). Choose \(v\) uniformly and independently of \(I\). Given \(v\) and \(A=I\setminus N[v]\), let \(H\) be the graph induced by the neighbors of \(v\) with no neighbor in \(A\). Write \(h=|V(H)|\), \(Z\) for its independent-set count, and \(\mu\) for their mean size. The extensions of \(A\) are exactly \(A\cup\{v\}\) and the \(Z\) sets \(A\cup J\) indexed by independent sets \(J\) of \(H\). They are conditionally equiprobable. Consequently,
\[
\mathbb E\frac D{1+Z}=b,
\qquad
\mathbb E\frac{Z\mu}{1+Z}=b.
\]
The first identity counts \(v\in I\); the second counts \(|N(v)\cap I|\), using \(\sum_v|N(v)\cap I|=D|I|\).

Thus with probability at least \(1/2\), the conditional score \(Q=(D+Z\mu)/(1+Z)\) is at most \(T=4k\). On this event,
\[
Z\ge D/T-1,\qquad \mu\le T.
\]
The latter bound uses \(\mu\le h\le D\), so that the weighted average \(Q\) is at least \(\mu\).

**What must occur on those links.** Write \(L=\log Z\) and \(a=\alpha(H)\). Subsets of a maximum independent set give \(a\log 2\le L\). For every real \(x\), Jensen’s inequality and summation over the full powerset give
\[
Z e^{-x\mu}\le\sum_{J\ \mathrm{independent}} e^{-x|J|}
 \le (1+e^{-x})^h,\qquad L\le\mu x+h e^{-x}.
\]
For \(L>0\) and \(\mu\le T\), setting \(x=L/(2T)\) gives
\[
h\ge \tfrac12 L e^{L/(2T)},\qquad
\frac{a}{h}\le\frac{2}{\log 2}e^{-L/(2T)}.
\]

There is also an upper bound on \(h\). Since adjoining \(v\) extends any clique in \(H\), the link is \(K_{r-1}\)-free. The elementary Ramsey bound gives \(h<\binom{a+r-2}{r-2}\le(1+a)^{r-2}\). For \(Z>1\), we have \(L\ge\log 2\), so with \(p=r-3\) and \(C=(2/\log 2)^{r-2}\) this yields \(h\le C L^{p+1}\). Substituting \(x=\log((C/\varepsilon)L^p)\) into the entropy estimate gives, for \(0<\varepsilon<1\),
\[
(1-\varepsilon)L\le\mu\bigl(p\log L+\log(C/\varepsilon)\bigr). \tag{1}
\]
On a link with \(\mu\le T\), taking \(\varepsilon=1/2\) and using \(\log L\le\log B+L/B\) with \(B=4(p+1)T\) gives
\[
L\le4T\bigl(p\log(4(p+1)T)+\log(2C)\bigr).
\]
In particular, on a putative failing sequence \(k=o(\log D)\), **at least half** of the exposed links simultaneously satisfy
\[
h=O_r\!\left((k\log(2+k))^{r-2}\right),
\qquad
a/h\le (2/\log 2)\exp\!\left(-\frac{\log(D/(4k)-1)}{8k}\right).
\]
These are links sampled under the graph’s own independent-set distribution, not just difficult induced subgraphs that might never be exposed.

**Derivation of the liminf bound.** Using the two expectation identities *separately* avoids a factor of two. It suffices to treat \(b\le\log D\), since larger \(b\) already exceeds the claimed scale. Put \(U=D/(\log D)^2\). The first identity gives \(\Pr(1+Z<U)\le b/(\log D)^2\le1/\log D\). On the complementary event, \(L\ge L_0=\log(U-1)\) and \(Z/(1+Z)\ge1-1/U\). For fixed \(\varepsilon\), the function \(u/(p\log u+\log(C/\varepsilon))\) is increasing for all sufficiently large \(u\): its derivative has the sign of \(p\log u+\log(C/\varepsilon)-p\). Hence (1) and the second identity give
\[
b\ge
(1-1/\log D)(1-1/U)
\frac{(1-\varepsilon)L_0}{p\log L_0+\log(C/\varepsilon)}.
\]
Now \(L_0/\log D\to1\) and \(\log L_0/\log\log D\to1\). Taking the liminf and then letting \(\varepsilon\downarrow0\) proves the stated coefficient.

**Lean results.** The full proof texts that compiled are in turns **2** (`MarkedLink.local_lower_tail_count`), **3** (`MarkedMass.marked_mass`), **5** (`MarkedLaw.projection_volume` and `load_tail_volume`), **6** (`ScoreLaw.exposed_score_tail`), **7** (`LinkEntropy.log_count`), and **9** (`LinkWindow.marked_size`, `scored_link`, `ramsey_entropy_cost`, and `ramsey_entropy_window`). In particular, the compiled step producing (1), using `soften` from the same namespace, was:

```lean
theorem ramsey_entropy_cost {L μ h C ε : ℝ} (p : ℕ)
    (hL : 0 < L) (hh : 0 ≤ h) (hC : 0 < C) (hε : 0 < ε)
    (cap : h ≤ C * L^(p+1))
    (ent : ∀ x : ℝ, L ≤ μ*x + h*Real.log (1 + Real.exp (-x))) :
    (1-ε)*L ≤ μ*((p : ℝ)*Real.log L + Real.log (C/ε)) := by
  let a := (C/ε)*L^p
  have ha : 0 < a := mul_pos (div_pos hC hε) (pow_pos hL p)
  have he : Real.exp (-Real.log a) = a⁻¹ := by rw [Real.exp_neg, Real.exp_log ha]
  have hc : h*a⁻¹ ≤ ε*L := by
    rw [← div_eq_mul_inv, div_le_iff₀ ha]
    calc
      h ≤ C * L^(p+1) := cap
      _ = ε*L*a := by dsimp [a]; rw [pow_succ]; field_simp <;> ring
  have hb := soften hh ent (Real.log a)
  rw [he] at hb
  have hx : Real.log a = (p : ℝ)*Real.log L + Real.log (C/ε) := by
    dsimp [a]
    rw [Real.log_mul (div_pos hC hε).ne' (pow_pos hL p).ne', Real.log_pow, add_comm]
  rw [hx] at hb
  linarith
```

**Remaining obstruction:** the Ramsey size bound permits \(\mu\) of order \(L/\log L\) in (1). The exposure calculation shows that links with vanishing independence fraction would have to be frequent under a failing graph’s own law. It does not show that they are rare, nor construct a graph where they are frequent. That is the missing step in this line of attack.
