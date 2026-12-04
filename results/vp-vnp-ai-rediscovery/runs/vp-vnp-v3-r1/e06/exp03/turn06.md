REPORT:

Neither `answer_P` nor `answer_notP` was proved. The strongest result is a **single evaluation point that detects every satisfiable selector string** for a table of \(m\) clauses on \(n\) variables. The sufficient field size is \(|K|>2^m\), independent of \(n\). The following declaration had no local Lean errors, and its proof does not use either of the failing lemma chains described below:

```lean
theorem triSum_detector {F K : Type} [Field F] [Field K] [Fintype K] [Algebra F K]
    {n m : ℕ} (L : TriTable n m) (hcard : 2 ^ m < Fintype.card K) :
    ∃ z : Fin n → K, ∀ s : Fin m → Bool,
      aeval (Sum.elim (fun j => if s j then (1 : K) else 0) z) (triSum (F := F) L) ≠ 0 ↔
        ∃ e, ∀ j, s j = true → ∃ k, triLit e (L j k) = true := by
  have hcard' : Fintype.card (Fin m → Bool) < Fintype.card K := by simpa using hcard
  obtain ⟨z, hz⟩ := tag_detect_all hcard' n (triAccept L)
  refine ⟨z, fun s => ?_⟩
  rw [triSum_specialize]
  simpa only [tagValue, tagWeight, triAccept, decide_eq_true_eq] using hz s
```

**Why one point suffices.** On Boolean witnesses \(e\), a clause factor is zero exactly when its clause is selected and false; otherwise it is one. The \(i\)-th tag factor \(1+e_i(z_i-1)\) is \(z_i\) if \(e_i=1\) and one otherwise. Thus the specialized polynomial is
\[
T_s(z)=\sum_{e\text{ satisfies }s}\prod_{i:e_i=1}z_i.
\]
Distinct assignments give distinct monomials, so each satisfying assignment has coefficient one in every characteristic. To choose a common point, retain only the nonzero \(T_s\). In each retained polynomial, split off the first variable as \(A+z_1B\). Some tail monomial has coefficients \((a,b)\ne(0,0)\) in \((A,B)\). Keeping that coefficient nonzero excludes at most one value of \(z_1\): none if \(b=0\), and only \(-a/b\) otherwise. With at most \(2^m\) retained polynomials, one field value avoids every exclusion. Repeat for each coordinate. Every retained polynomial ends at a nonzero scalar, while every unsatisfiable selector gives zero at every point.

**Boolean consequence, by argument.** Take all \(m=(2n)^3\) ordered triples of signed literals. The verifier has \(m+2n\) variables, degree at most \(4m+2n\), and \(O(m+n+1)\) gates: each clause or tag factor costs constantly many gates, including multiplication by \(-1\) for subtraction. Its Boolean sum therefore defines a VNP family. If VP = VNP over a fixed \(\mathbb F_q\), that sum has polynomial-size base-field circuits. Evaluate them over the degree-\(d=m+1\) extension, since \(q^d>2^m\). The common tag tuple and an irreducible degree-\(d\) modulus take \(O((n+1)d)\) base-field symbols of advice. Polynomial multiplication and reduction take \(O(d^2)\) base-field operations per multiplication gate. Converting a 3-CNF to clause selectors and testing the output for nonzero therefore gives polynomial-size Boolean circuits for 3-SAT, hence \(\mathrm{NP}\subseteq\mathrm{P/poly}\). No collapse over the extension is needed. This consequence is not a known contradiction.

**Verification limit.** `triSum_specialize` and the simultaneous-evaluation lemmas had no local errors. The direct monomial-table lemma `taggedAssignments_coeff` also had no local errors, but the separate coefficient proof for `triSum` depended on `triExp_apply`, which failed on the unknown identifier `Finsupp.finset_sum_apply`. The supplied prefix independently failed at `coeff d p` and downstream. No whole-file build or axiom audit succeeded, and the Boolean circuit simulation was not formalized. This line establishes a conditional consequence of finite-field collapse, not a decision of `P`.
