REPORT:

Neither `answer_P` nor `answer_notP` is proved. **A polynomial-size verifier need not admit any pointwise-exact cut with polynomially many odd fibers.** Over \(\mathbb F_2\), there is a verifier with \(1+6r\) gates and degree at most \(r\) for which every exact cut has \(2^r\) odd fibers, yet its Boolean sum is the constant \(1\).

The verifier is
\[
K_r(x,y)=\prod_{i=1}^r(1+x_i+y_i).
\]
Write \(R_e(x)=K_r(x,e)\). At a Boolean point \(a\), each factor is \(1\) exactly when \(a_i=e_i\), so \(R_e(a)=[a=e]\). Consequently:

- If \(R_e=v(h(e))\) for every \(e\), then \(h\) is injective: two distinct rows are distinguished by evaluation at one of their indices. Every occupied fiber is therefore a singleton.
- Even polynomial weights cannot compensate for omitting a row. If \(\sum_{e\in T}w_e(x)R_e(x)=1\) and \(a\notin T\), evaluation at \(a\) gives \(0=1\).
- Nevertheless, summing the product coordinatewise gives \(\sum_e R_e=\prod_i((1+x_i)+(1+x_i+1))=1\). Each factor needs at most five gates; starting with a constant-one gate and multiplying in each factor gives the stated \(1+6r\) bound.

This obstruction is not specific to a constant output. For \(r\ge2\), tag the rows of any verifier by replacing \(q(x,e)\) with \(q(x,e)+\sum_i e_i z_i\), using fresh visible variables. The coefficient of \(z_i\) recovers \(e_i\), so every exact cut is injective. The sum is unchanged because each \(z_i\) occurs \(2^{r-1}\) times. Thus the number of odd fibers can be forced to its maximum without changing the polynomial whose circuit size matters.

**What compression does prove.** Let \(T\) be the set of outputs of \(h\) with odd fiber cardinality. Grouping by fibers gives \(\sum_e C(x,h(e))=\sum_{b\in T}C(x,b)\). If the outer circuit has \(s\) gates, specialization replaces each bit input by a constant gate. Starting with zero and adding one specialized copy per \(b\) costs at most \(1+|T|(s+1)\) gates. No algorithm to find \(T\) is needed.

For polynomial coordinates \(h_i\), the parity of the fiber at \(b\) is the coefficient of \(y_1\cdots y_r\) in the Boolean reduction of \(\prod_i(1+h_i+b_i)\). The product evaluates to the fiber indicator; reduction preserves Boolean evaluations. Each resulting squarefree monomial missing a variable has even Boolean sum by pairing assignments that differ in that variable. The full monomial sums to one.

There is also a sharp restriction on *nonempty* \(T\). If the reduced coordinates have degree at most \(D>0\), then
\[
|T|\ \ge\ 2^{\lceil r/D\rceil}.
\]
To see this, repeatedly split the current subset of \(T\) on a coordinate where two points differ, retaining the smaller nonempty side. The selected coordinates \(S\) isolate one point and satisfy \(2^{|S|}\le |T|\). Their cylinder therefore has odd preimage. Its indicator has degree at most \(\sum_{i\in S}\deg_{\rm Bool}(h_i)\le |S|D\); if this were below \(r\), its Boolean sum would vanish. The bound is attained for \(r>0\): partition the witnesses into \(\lceil r/D\rceil\) nonempty blocks of size at most \(D\) and output each block’s AND. A block of size \(j\) has fiber sizes \(1\) and \(2^j-1\), both odd, so every output fiber is odd.

Key Lean declarations from turns 4, 7, and 9, respectively, in their original namespaces:

```lean
theorem computes_odd_cut {V : Type} {r k s : ℕ} (h : Bits r → Bits k)
    {q : MvPolynomial (V ⊕ Fin k) K} (hq : Computes q s) :
    Computes (∑ e : Bits r, plugBits (h e) q) (1 + (oddImage h).card * (s+1)) := by
  rw [compress h (fun b => plugBits b q)]
  exact computes_finset_cut _ (fun b => computes_plug b hq) _

theorem odd_image_degree_certificate {r k : ℕ} (h : Fin k → WitPoly r)
    (hn : (oddImage (encode h)).Nonempty) :
    ∃ S : Finset (Fin k), 2 ^ S.card ≤ (oddImage (encode h)).card ∧
      r ≤ ∑ i ∈ S, (reduce (h i)).totalDegree := by
  obtain ⟨a, S, _, hs, hone⟩ := odd_cylinder _ hn
  refine ⟨S, hs, ?_⟩
  by_contra! hlt
  exact zero_ne_one ((even_cylinder h S a hlt).symm.trans hone)

theorem all_exact_cuts_exponential {r k : ℕ} (h : Bits r → Bits k) (v : Bits k → Visible r)
    (hf : ∀ e, plugBits e (kernel r) = v (h e)) : (oddImage h).card = 2 ^ r :=
  oddImage_card_of_injective h (cut_injective h v hf)
```

Lean reported no errors in the new declarations on those turns, but the submissions did **not** compile cleanly end to end: the injected `l09` used `coeff d p` instead of `p.coeff d`, and `l11` failed downstream. There is no axiom-audited proof of either target. The exact-cut route is ruled out as a universal compression strategy; the argument does not rule out rewrites that preserve only the sum rather than every row.
