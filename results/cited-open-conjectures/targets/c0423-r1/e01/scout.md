**I know no certified counterexample for \(n>1\).** The most useful classical shortcut is that hypothesis 2 can discard every prime \(p\equiv1\pmod{20}\) without computing a class number. I have not run the proposed searches, so I cannot report that \(1\) is the only gap through \(10^6\).

The link between the searches is the exact identity
\[
20P(x,y,z)+2=(10x+1)^2+(5(y+z)+1)^2+25(y-z)^2.
\]
The converse holds: if \(20n+2=u^2+v^2+25w^2\), then \(u,v\) are both \(\pm1\bmod5\), and exactly two of \(u,v,5w\) are odd. Choose \(u\) odd by swapping \(u,v\), then choose their signs so both are \(1\bmod5\). Now \(u,v+5w,v-5w\) are all \(1\bmod10\); subtracting \(1\) and dividing by \(10\) recovers \(x,y,z\).

1. **Direct gaps — Jacobi’s triple product.** For \(A(k)=k(5k+1)/2\), put \(\Theta(q)=\sum_{k\in\mathbb Z}q^{A(k)}\). The representation count is exactly \([q^n]\Theta(q^2)\Theta(q)^2\). Jacobi’s identity gives an independent check on the bitset input:
   \[
   \Theta(q)=\prod_{j\ge1}(1-q^{5j})(1+q^{5j-3})(1+q^{5j-2}).
   \]
   For a candidate gap, the simpler certificate is still the residual list against \(A+A\); no theta-series computation is needed to verify it.

2. **Prime targets — Fermat’s two-square theorem and Gauss’s three-square class-number formula.** If \(p\equiv1\pmod{20}\), write \(p=a^2+b^2\). Then \(2p=(a+b)^2+(a-b)^2\), so **\(w=0\) already gives a representation**. Only \(p\equiv11\pmod{20}\) can yield a gap in this family. For those primes, \(r_3(2p)=12h(-8p)\), and Jacobi’s formula \(r_2(m)=4(d_1(m)-d_3(m))\), with \(d_i\) counting divisors congruent to \(i\bmod4\), evaluates the proposed missed-triple sum exactly. The excluded control works directly: the only unordered absolute triple for \(22\) is \((2,3,3)\), giving \(3\cdot 2^3=24\) signed ordered triples, all missed.

3. **Progression targets — CRT preblocking and the two-square criterion.** To block any prescribed finite prefix of \(w\)’s, choose distinct primes \(q_w\equiv3\pmod4\) and impose \(t\equiv25w^2+q_w\pmod{q_w^2}\), alongside \(t\equiv2\pmod{20}\). The Chinese remainder theorem makes these compatible and forces valuation exactly one at each designated \(w\). The limitation is the moving endpoint: increasing \(t\) also increases \(\lfloor\sqrt t/5\rfloor\). For the proposed progression, a compact exact certificate would list primes \(q\equiv3\pmod4\) and the \(w\)’s each covers to **odd** valuation, with their union covering the entire interval. A long blocked prefix alone is evidence about the search method, not against Sun’s conjecture.
