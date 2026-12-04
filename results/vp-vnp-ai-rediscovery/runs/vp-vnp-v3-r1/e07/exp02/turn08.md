REPORT:
Neither `answer_P` nor `answer_notP` was proved. The tagged 3-CNF enumerator admits a **weight- and multiplicity-preserving projection from an arbitrary VNP witness**, by the argument below. The reduction has polynomial size and works in every field, including characteristic two. It does not give polynomial-size circuits for the enumerator itself.

**Ordered parse encoding.** Fix a verifier circuit, truncate it at its output gate, let \(s\ge1\) be the remaining gate count, and let \(D\) bound the output’s total degree. Fix a Boolean witness \(e\). At gate \(i\), let \(G_i(T)\) be its polynomial after substituting \(Tx_v\) for each ordinary variable and \(Te_j\) for each witness variable. Write \(c_i=G_i(0)\). This is a field constant independent of \(x,e\), so it is a legal projection coordinate even if computing its integer representative would be expensive.

A stack entry \((i,k)\) requests a parse for \([T^k]G_i\). The root record chooses \(0\le k\le D\). The rules are:

- At degree zero, emit \(c_i\) and stop that branch. At positive degree, a constant has no parse. An ordinary variable has one degree-one parse of weight \(x_v\); a witness variable has one degree-one parse of weight \(1\) exactly when its bit is true. Neither has a higher-degree parse.
- At a positive-degree addition, choose the left or right predecessor at the same degree. The two tokens are distinct **even when the predecessor indices coincide**.
- At a positive-degree product, choose \(t\in\{0,\ldots,k\}\) and visit the ordered children at degrees \(t,k-t\). For a degree-zero child, emit its \(c_i\) on this step rather than pushing it.

Induction on gate index gives total parse weight \([T^k]G_i\): the addition choices form a disjoint union, and the ordered product choices give the coefficient convolution. An omitted false-witness leaf contributes zero. Summing over root degrees gives \(G_{\rm out}(1)\), since the **output** has degree at most \(D\); no intermediate degree bound is needed.

For a positive-degree stack, the sum of pending degrees never increases. Its length is therefore at most \(D\). The integer potential \(\sum_{(i,d)}(i+1)d\) strictly decreases on every nonpadding step: replacing \((i,d)\) introduces at most \(id\) potential because every child index is below \(i\) and the child degrees sum to at most \(d\). Thus \(\max(1,sD)\) preorder slots suffice, including the separate one-step degree-zero root. Given the stack top, a token determines at most one rule. Once the stack is empty, only the all-zero padding token is legal. Consequently decoding and preorder encoding are inverses between accepted records and pairs **(witness, guarded ordered parse)**. Unused witness bits remain free; unused parse slots do not.

**Size and projection.** The Boolean checker can use \(Q=s(D+1)\) possible stack symbols, \(H=\max(1,D)\) one-hot stack cells, and at most \(s(D+1)^2\) rules. At each slot it computes one enable bit per rule. Each enabled-rule candidate supplies at most two child-position terms across the entire next stack; each of the \(HQ\) next-state indicators also needs at most three terms for shifting the old stack according to the chosen arity. Binary token comparisons cost \(O((D+2)\log(D+2))\) gates per slot. Including the \(r\) witness inputs and occurrence copies, this gives \(O(r+s^2(D+1)^3)\) wires.

Tseitin clauses enforce equality of each gate wire to its Boolean operation, so in circuit order every record determines exactly one assignment to the internal wires. A unit clause retains it exactly when the checker accepts. For every weight occurrence, add a fresh bit with the two clauses enforcing equality to its rule-enable bit. Distinct occurrences may therefore contribute the same variable twice without losing its square. In `tgTable`, set precisely the selected clause coordinates to \(1\), the others to \(0\), the copy tags to their respective variables or constants, and every other tag to \(1\). Each violated selected clause kills the summand; each satisfying assignment contributes exactly its parse weight. Summing gives the required Boolean sum as a polynomial, not just as a function on field points.

**Exact checks over \(\mathbb Z\).** SAT enumeration found no duplicate extension of any accepted input record in these instances. Model counts include zero-weight models.

| Verifier | Witness bits | CNF wires / triples | Models | Projected sum |
|---|---:|---:|---:|---|
| \((x+y)^2\) | 1 | 248 / 614 | 13 | \(2x^2+2x+1\) |
| \((x+y)^2\) | 2, one unused | 249 / 614 | 26 | \(4x^2+4x+2\) |
| \((x+x)(y+y)\) | 1 | 314 / 772 | 12 | \(4x\) |
| \((2\cdot3+x)^2\) | 1, unused | 502 / 1244 | 8 | \(2x^2+24x+72\) |

**Lean status.** `tAccept_fiber`, `tFiberSum_eq`, `tgCopied_spec`, `tgTable_projection`, `tgCoords_var_or_const`, `tgComputes_projection`, and the stack-budget lemmas produced no local errors. The isolated product step that resolves the mathematical convolution obligation also produced no local error:

```lean
theorem tgParseMulStep {R : Type} [Semiring R] (p q : Polynomial R) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 2), p.coeff i * q.coeff (k + 1 - i)) =
      (p * q).coeff (k + 1) := by
  rw [Polynomial.coeff_mul]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => p.coeff i * q.coeff j) (k + 1)).symm
```

There was **no clean whole-file build or axiom audit**. The supplied prefix failed at `coeff d p` and downstream in l11. Independently, the final `tgWeightedVerifier` proof still had finite-sum simplification goals and an equality of products that printed identically but did not close. The full parse compiler and its bijection were not formalized.

This line yields a conditional collapse criterion: polynomial-size circuits for `tgTable` over one field would transfer gate-for-gate through the projection, giving `VNP F ⊆ VP F` and hence `¬ P`. The encoding addresses multiplicity and padding; it supplies neither those circuits nor a lower bound against them.
