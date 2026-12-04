REPORT:

Neither `answer_P` nor `answer_notP` is proved. The retained-witness argument gives an explicit upper bound: over any characteristic-two commutative semiring, the Boolean sum of an \(m\)-gate verifier with retained width \(w\) has a circuit of at most \((m+1)2^w(2\cdot 2^w+7)\) gates. No bound on intermediate degrees is needed.

The main Lean result is `Problem.Retained.Plan.extract` (full proof in turn 8). With `[CommSemiring F] [CharP F 2]`, its type after the implicit parameters is:

```lean
(d : Plan V F r m) → (out : ℕ) → out < m → (b : ℕ) →
  (∀ i < m, 2 ^ (d.K i).card ≤ b) →
  Computes (∑ e : Fin r → Bool,
    aeval (Sum.elim (X : V → MvPolynomial V F) fun i => if e i then 1 else 0) (d.pol out))
    ((m + 1) * (b * (2 * b + 7)))
```

**Why the bound holds.** For each gate, the table entry at \(u\subseteq K\) sums over all assignments on its witness scope \(S\) whose restriction to \(K\) is \(u\). Summing entries of a finer table gives the requested coarser entry.

- At a product of distinct children, both retain their entire scope overlap. Two compatible child assignments therefore glue to a unique parent assignment, with restriction as the inverse. Multiply the corresponding child entries and sum. Crucially, a compatible pair of child keys determines **one** parent key: with at most \(b=2^w\) keys per child, there are at most \(b^2\) products **across the whole parent table**, not per entry.
- At a square, first sum out any extra retained child bits, then square once. Frobenius gives \(\sum h(e)^2=(\sum h(e))^2\), so the square introduces no overlap request.
- At an addition, a child with scope \(A\) contributes its projected entry multiplied by \(2^{|S\setminus(A\cup K)|}\), the number of assignments to missing free bits. This scalar costs one literal and one multiplication. The same rule at the output accounts for declared witnesses absent from its scope.

Each row thus costs at most \(b(2b+7)\) gates. The construction stores each row once on a shared tape; one final row produces the unrestricted Boolean sum. Turn 9’s `Plan.exists_least_of_computes` labels repeated-input multiplications as squares, and `leastK_minimal` proves that seeding overlaps and propagating requests gives the least retained sets **for that labeling**.

**Verification status.** The complete turn-8 extractor and turn-9 least-plan blocks contained no `sorry` and produced no errors in their own declarations. Both runs nevertheless exited 1: the injected library’s l09 used the unrecognized `coeff d p`, and l11 failed downstream. These were not clean whole-file builds or axiom audits.

**What remains open.** Logarithmic retained width suffices for polynomial extraction. Consequently, in characteristic two the subclass of VNP families admitting polynomial-size verifiers of logarithmic retained width is exactly VP: the bound gives one inclusion, and VP’s zero-witness representation gives the other. But a wide tape need not compute a hard sum. For example, let \(h=\prod_{i=1}^r y_i\). The final product in \(h(h+x)\) forces all \(r\) witnesses to be retained by both children. Rewriting the *same polynomial* as \(h^2+xh\) gives width zero: the square is exempt and all other products have disjoint witness scopes. Its Boolean sum is \(1+x\), since only the all-ones assignment contributes. The missing step is a polynomial-size low-width rewrite for **arbitrary** verifiers over even one characteristic-two field; the least-set theorem does not supply one.
