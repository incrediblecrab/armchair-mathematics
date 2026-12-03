REPORT:

Neither `answer_P` nor `answer_notP` was proved. The parameter lift gives a **necessary condition for `P`**: for every field `k`, some family in `VNP k` must remain outside VP after base change to `AlgebraicClosure k`. Turn 7 printed the type of this theorem and reported no errors in the new declarations. The whole file did not compile cleanly.

**Single-circuit lift.** Let \(k\to K\) be a field map and let an \(s\)-gate circuit over \(K\) compute \(p\) of degree at most \(d\). Give each gate \(t\) a free parameter \(Z_t\). Set \(H_{t,0}=Z_t\). For \(1\le j\le d\), a variable gate contributes its variable at \(j=1\) and zero otherwise; a scalar gate contributes zero; addition acts layerwise; and a product of gates \(u,v\) contributes \(\sum_{a+b=j}H_{u,a}H_{v,b}\).

Specialize \(Z_t\) to the constant coefficient of gate polynomial \(\ell_t\). By gate induction, \(H_{t,j}\) then equals \([T^j]\ell_t(Tx)\): the zero layer holds by the choice of parameter, and the product step is coefficient convolution. Thus summing the output layers recovers \(p\) by setting \(T=1\). Only the **output** needs degree at most \(d\); higher intermediate layers cannot contribute to a lower product layer.

Counting parameters as variables, \(\deg H_{t,j}\le(t+1)j\) for \(j>0\). A product term with both indices positive has degree at most \(t(a+b)=tj\) by induction. If one index is zero, its parameter contributes one, giving \(1+tj\le(t+1)j\). The lifted output therefore has degree at most \(\max(1,sd)\). Keeping earlier layers available, a product layer costs at most one zero gate, \(j+1\) multiplications and \(j+1\) additions. Including the output sum, `computes_lift_sum` gives the gate bound
\[
s(d+1)\bigl(1+2(d+1)\bigr)+d+2.
\]

**Family consequence.** Apply the lift to each verifier with \(d=s=n^a+a\), keeping parameters free and the original witness bits Boolean. Parameter substitution commutes with each Boolean evaluation and hence with their sum. The lifted verifier has at most \(2s\) variables, and its degree and gate count are bounded by \(10(s+1)^3\), which `lift_budget_envelope` bounds by a single \(n^b+b\) for all \(n\), including \(0,1\). Consequently, for every \(f\in\mathrm{VNP}(K)\) there is \(h\in\mathrm{VNP}(k)\) such that a VP circuit family for \(h_K\) specializes to one for \(f\): each parameter input becomes one constant gate, with no increase in size or degree. Taking the contrapositive at \(K=\bar k\) gives the final declaration from turn 7:

```lean
theorem closureWitness_necessary (hP : P) (k : Type) [Field k] :
    ∃ h ∈ VNP k, paramBaseChange (algebraMap k (AlgebraicClosure k)) h ∉ VP (AlgebraicClosure k) :=
  strongWitness_of_separation _ (hP (AlgebraicClosure k))
```

**Verification limit.** Turn 7 contains the lift and its dependencies; its only supplied circuit lemma is `computes_rename`. The run exited 1 on earlier `coeff d p` errors in the supplied characteristic-two prefix and downstream unsolved goals. There was no clean end-to-end build or axiom audit. The separate finite-extension specialization dependencies for sufficiency were not restored, so I do not claim a checked equivalence. This line provides a reduction, not a separation: it constructs a hard prime-field family **from** a hard family over the closure, but supplies no such hard family and no field with `VP = VNP`.
