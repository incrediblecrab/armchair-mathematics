REPORT: Neither `answer_P` nor `answer_notP` was proved. Three conditional lemmas compiled without `sorry`; no separate axiom audit was performed.

The strongest, `invariant_of_iterated_scalar_moment_decay`, gives a nontrivial closed invariant subspace if bounded sequences \(x_n,y_m\) each have an inner product with a fixed anchor bounded away from zero in modulus, and for every \(k\ge0\) and \(\varepsilon>0\),
\[
|\langle y_m,T^k x_n\rangle|\le\varepsilon
\quad\text{for all sufficiently large \(n\), then all sufficiently large \(m\) depending on \(n\).}
\]
The proof extracts nonzero weak ultralimits \(w,v\) with \(\langle v,T^kw\rangle=0\) for every \(k\). Thus the closed orbit span of \(w\) lies in \(v^\perp\). Decay only along \(m=n\) does not justify this step.

`invariant_of_pinned_defect_in_proper_relation` extracts a nonzero vertical vector from a proper closed \(T\oplus T\)-invariant relation under its boundedness and anchor hypotheses. `common_invariant_of_dually_bounded_interpolation` identifies \(\{z:\sup_m\|B_m^*z\|<\infty\}^{\perp}\) as a nontrivial common invariant subspace for operators commuting with every \(B_m\), under its interpolation hypotheses.

The remaining positive gap is to construct witnesses for arbitrary \(T\). A concrete next target is to choose bounded \(x_n,y_m\) preserving both fixed anchors while enforcing \(|\langle y_m,T^kx_n\rangle|\le2^{-n}\) whenever \(k\le n\le m\). This would give the required iterated estimate. No such construction, or operator for which every nonzero vector is cyclic, was established.
