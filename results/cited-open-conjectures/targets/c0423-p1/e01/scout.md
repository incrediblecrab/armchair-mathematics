**I know of no certified counterexample with \(n>1\).** The control \(n=1\) is a genuine miss, but it does not contradict Sun’s conjecture. Three classical techniques give independent checks on the proposed searches:

1. **Direct interval search — Jacobi’s triple product.** For \(A(j)=j(5j+1)/2\), the identity gives
   \[
   F(q)=\sum_{j\in\mathbb Z}q^{A(j)}
       =\prod_{m\ge1}(1-q^{5m})(1+q^{5m-2})(1+q^{5m-3}).
   \]
   The coefficient of \(q^n\) in \(F(q^2)F(q)^2\) is exactly the number of ordered representations by \(P\). Truncating modulo \(q^{1{,}000{,}001}\) therefore gives an independent check on the bitset search, directly from \(P\). The coefficient at \(q^1\) is zero because the least positive \(A(j)\) is \(A(-1)=2\).

2. **Prime candidates — Gauss reduction and a binary-form shortcut.** For the proposed \(t=2p\), Gauss’s three-square formula gives \(r_3(t)=12h(-8p)\), counting signs and order. The reduced-form enumeration counts both signs of \(2j\) when \(0<2|j|<a<c\), but only the nonnegative sign when \(2|j|=a\) or \(a=c\). At the control \(p=11\), the full reduced list is \([1,0,22],[2,0,11]\); the sole sorted positive triple is \((2,3,3)\), of weight \(24\). Thus \(12h-W=24-24=0\) exactly. For larger primes, **Cornacchia’s algorithm** offers an early rejection: if \(p=a^2+50b^2\), then \(2p=a^2+a^2+25(2b)^2\). This supplies a witness without computing \(h\) or \(W\); failure of the shortcut says nothing against representation.

3. **Composite progression — sieve the provable gaps first.** For \(t=22+1{,}067{,}220k\), reduction modulo \(9,49,121\) gives the following exact valuation-one classes for \(m=t-25w^2\):
   \[
   \begin{aligned}
   v_3(m)=1&\iff w\equiv\pm1,\pm2\pmod9,\\
   v_7(m)=1&\iff w\equiv\pm3\pmod7\ \text{and }w\not\equiv\pm17\pmod{49},\\
   v_{11}(m)=1&\iff 11\mid w.
   \end{aligned}
   \]
   **Test \(w=6\) first:** it is admissible throughout the proposed range, and \(m=1{,}067{,}220k-878\) is coprime to \(3\cdot7\cdot11\). If its factorization has no prime \(q\equiv3\pmod4\) to odd valuation, the two-square theorem immediately rejects that \(k\). Conversely, a counterexample certificate need not give full factorizations: one prime with verified odd valuation for each \(w\) suffices.

I have not computed the million-term interval or the proposed prime and composite samples. The exact checks above recover the excluded control and narrow the searches; they do not establish another miss or prove the conjecture.
