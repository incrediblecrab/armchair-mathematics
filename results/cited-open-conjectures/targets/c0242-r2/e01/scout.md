I know of no explicit counterexample. **The periodic-profile hypothesis with one, two, or three actual flips can be ruled out for every \(n>8192\)** using classical binomial congruences. The reflected-pattern and five-jump hypotheses remain open in this analysis.

1. **Periodic profiles: Fleck’s congruence and Kummer’s theorem.** Write \(m_j(F)=\sum_k(-1)^k\binom nk k^jF(k)\). Let \(H\) have prime period \(p\in\{3,5,7\}\). For every integer polynomial \(P\) of degree at most two,
   \[
   p^E\mid \sum_k(-1)^k\binom nk P(k)H(k),\qquad E=\left\lfloor\frac{n-3}{p-1}\right\rfloor .
   \]
   Indeed, in the falling-factorial basis, the term of order \(j\) reduces to alternating residue-class sums in row \(n-j\). Fleck’s congruence makes each divisible by \(p^{\lfloor(n-j-1)/(p-1)\rfloor}\).

   Now suppose a nonempty set \(A\) of at most three flips gives \(m_0(F)=m_1(F)=m_2(F)=0\). Pick \(a\in A\) and take \(P(X)=\prod_{b\in A\setminus\{a\}}(X-b)\). This isolates one flip, forcing \(p^E\mid\binom na P(a)\). But Kummer’s carry formula gives \(v_p\binom na\le\lfloor\log_p n\rfloor\), and each of the at most two nonzero differences \(a-b\) has the same valuation bound. Thus the valuation is at most \(3\lfloor\log_p n\rfloor<E\), a contradiction. **No modular root search is needed for these flips.** For *zero* flips, \(q_H(X+p)-q_H(X)\) already gives \(\deg q_H\ge n-p+2\) by root counting, excluding \(p=3,5\). For \(p=7\), an exact baseline test is to compute the residue-class sums as the coefficients of \((1-z)^{n-j}\bmod(z^7-1)\).

2. **Reflected short patterns: a deficit-three control and an even-\(n\) exclusion.** At \(n=4t^2-1\), \(t\ge2\), take \(k=2t^2-t-1\) and support \(\{k,k+1,n-k-1,n-k\}\). With \(d=n-2k=2t+1\), the identity \(\binom nk d=\binom n{k+1}(d-2)\) kills the first centered moment; reflection kills the zeroth and second. In raw moments the exact certificate is
   \[
   (m_0,m_1,m_2,m_3)=\left(0,0,0,\,(-1)^{k+1}\binom nk d(d-1)\right).
   \]
   Thus \(n=15\), support \(\{5,6,9,10\}\), gives \((0,0,0,60060)\): a near miss, not a counterexample. For the proposed **even** \(n\), reflection instead doubles the left-half zeroth moment. Every contiguous \(B\) can be discarded immediately: its binomial coefficients strictly increase, so their alternating sum cannot vanish. For masks with gaps, the classical binary Krawtchouk polynomial \(K_2(x;n)=((n-2x)^2-n)/2\) gives the second test once \(m_0=0\).

3. **Five jumps: use the divided-difference weights as an exact certificate.** Put \(N=n-1\). For five same-parity jump positions \(b_0<\cdots<b_4\), form the positive integers
   \[
   C_i=\binom N{b_i}\prod_{j\ne i}|b_i-b_j|.
   \]
   **Equality of all five \(C_i\) is necessary and sufficient** for the proposed profile to have deficit four. The classical fourth divided difference has weights \(1/\prod_{j\ne i}(b_i-b_j)\); it annihilates cubics and takes \(X^4\) to \(1\). These weights therefore give the unique null relation, with exactly the alternating signs of the jumps. If their common product is \(C_i=C\), converting from first-difference moments back to the profile starting at \(F(0)=0\) gives
   \[
   m_0(F)=\cdots=m_3(F)=0,\qquad m_4(F)=(-1)^{b_0+1}\frac{n}{n-4}C\ne0.
   \]
   This gives a direct integer check on any hash match. I have no five positions satisfying it, and no exhaustive exclusion for the noncontiguous reflected masks.
