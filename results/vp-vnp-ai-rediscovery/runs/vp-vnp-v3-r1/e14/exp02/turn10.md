REPORT:

Neither `answer_P` nor `answer_notP` was proved. The cut-wire argument gives a circuit bound over \(\mathbb F_2\) that is polynomial for **bounded gate surplus**, regardless of intermediate degrees or how many witnesses a copied wire depends on. The bound below is a mathematical result; the end-to-end Lean proof did not compile.

Let \(q\) have a verifier circuit of at most \(m\) gates, let \(S=\sum_e q(x,e)\ne0\), and let \(v\) be the number of variables occurring in \(S\). Trim the circuit to the ancestors of its output and merge identical input leaves. Write \(L\) for the resulting number of leaves and \(g\) for the number of binary gates. Let \(B\) be the least power of two strictly greater than \(\deg S\). Then
\[
\boxed{\quad
\operatorname{size}(S)\ \le\ 2+LB+(8gB^4+B)(2B)^k,\qquad
k=g-L+1\le m-2(r+v)+1 .
\quad}
\]
If \(S=0\), one constant gate suffices.

1. **Count the copies.** There are \(2g\) operand occurrences, counting both uses in a square. Every non-output node has at least one use. A node with \(a\) uses needs \(a-1\) binary copies to supply them, so the total is \(k=2g-(g+L-1)\). Every witness must occur at a leaf: otherwise flipping the missing bit pairs identical summands, giving \(S=0\). Every visible variable in \(S\) must also occur at a leaf. Thus \(L\ge r+v\), and \(g+L\le m\) gives the claimed inequality.

2. **Bound the moment indices.** Work in \(R=\mathbb F_2[x][t]/(t^B)\), scaling each visible input to \(tx_v\). At any Boolean assignment, every gate value is \(z=c+th\) with \(c\in\mathbb F_2\). Frobenius gives \(z^B=c\), hence \(z^{2B}=z^B\). Put \(K=2B\). An exponent \(a<B\) is retained unchanged; an exponent \(a\ge B\) reduces to \(\rho(a)=B+((a-B)\bmod B)\). This uses only the constant term of each gate, not its degree.

3. **Contract the circuit.** For live wires \(z_w\), represent their joint moments by a sum of factored rows:
   \[
   \sum_e\prod_w z_w(e)^{i_w}
     =\sum_\alpha\prod_w u_{\alpha,w}(i_w),\qquad 0\le i_w<K.
   \]
   Initially one row suffices. Each distinct witness leaf contributes \(0\) at index zero and \(1\) at every positive index, since these are the sums of the two bit powers. The other leaves contribute their ordinary powers. This factors the initial sum because each witness occurs exactly once among the merged leaves.

   A product replaces two row entries \(u,w\) by \(i\mapsto u(i)w(i)\). An addition replaces them by \(i\mapsto\sum_{a=0}^i\binom ia u(a)w(i-a)\), by the binomial theorem. A copy replaces one row by \(K\) rows indexed by \(h\), with entries \(\mathbf1_{i=h}\) and \(u(\rho(h+j))\) on the two outgoing wires. Summing over \(h\) selects \(u(\rho(i+j))\), exactly the incoming moment required for the two uses. No independence of the copied wires is assumed.

4. **Recover and count gates.** There are at most \(K^k\) rows. At the output, index \(1\) gives \(S(tx)\) modulo \(t^B\). Since \(\deg S<B\), summing its \(B\) coefficients recovers \(S(x)\). This last step is coefficient readout, **not** substitution of \(t=1\) in the quotient.

   Two constant gates and at most \(LB\) gates supply all initial coefficients: each visible leaf needs only the powers \(x_v^i\) for \(i<B\), obtainable by successive multiplication. Copies then only reindex existing coefficients. At an addition gate, each of the \(KB\) coefficient entries per row is a sum of at most \(KB\) products: at most \(K\) binomial terms and \(B\) convolution terms each. Binomial coefficients are bits, so zero terms can be omitted. This costs at most \(2K^2B^2\) gates per row; a product gate costs no more. Final readout takes at most \(BK^k\) additions. Substituting \(K=2B\) gives the displayed bound.

Only monomials containing all \(r\) witnesses survive summation, so \(\deg S\le\deg q-r\). In the budget regime \(\deg q\le m\), the bound is therefore \(O((m+1)^5)(2B)^k\). In particular, bounded \(m-2(r+v)+1\) excludes superpolynomial output size. More generally, \(k\log(2B)=O(\log(m+2))\) suffices. Nothing established here forces that condition for arbitrary verifiers.

**Lean status.** `WireSchedule.of_computes` (turn 5), `WireJet.assignment_cap`, `WireJet.pow_ix`, and `WireContract.Tape.contract_correct` (turn 9) had no errors reported in their declarations. For example, the power-reduction lemma and its definition were:

```lean
def ix (b : ℕ) (hb : 0 < b) (n : ℕ) : Fin (2*b) :=
  if h : n < b then ⟨n, by omega⟩
  else ⟨b + (n-b)%b, by have := Nat.mod_lt (n-b) hb; omega⟩

theorem pow_ix {R : Type} [Monoid R] (z : R) (b : ℕ) (hb : 0 < b)
    (hz : z ^ (2*b) = z ^ b) (n : ℕ) : z^n = z^(ix b hb n).val := by
  by_cases hn : n < b
  · simp [ix, hn]
  · have hh : z^b * z^b = z^b := by simpa only [two_mul, pow_add] using hz
    have absorb (k : ℕ) : z^b * (z^b)^k = z^b := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← mul_assoc, ih, hh]
    have he : n = b + b*((n-b)/b) + (n-b)%b := by
      have := Nat.mod_add_div (n-b) b
      omega
    calc
      z^n = z^(b + b*((n-b)/b) + (n-b)%b) := congrArg (fun k : ℕ => z^k) he
      _ = z^(ix b hb n).val := by
        rw [pow_add, pow_add, pow_mul, absorb]
        simp only [ix, dif_neg hn, pow_add]
```

Every full run exited 1. In addition to the replayed prefix’s `coeff d p` error, turn 9 required a `noncomputable` readout, left `2 = 0` open in `bit_factor`, and selected the wrong `antidiagonal` in `mul_entry`. The conversion from the trimmed multiset schedule to the indexed tape and the construction of its initial coefficient pool were not joined in Lean. Thus `Tape.extract_from_pool` is not a verified end-to-end milestone, and there is no axiom-audited proof of either requested answer.
