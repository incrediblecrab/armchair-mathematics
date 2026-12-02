REPORT:
No counterexample: all 231 prime pairs \(11\le s<r\le101\) gave \(U=V=1\). At the seed \((n,m)=(715,1430)\), the degree-480 sum yielded no transferred factor. The parent \(E\) had no cyclotomic factor; stripping \(\Phi_1^2\Phi_2\Phi_3\Phi_6\) from \(O\) left \((\deg E_0,\deg O_0)=(20,12)\).

**The fresh-prime transfer cannot work, even beyond the tested range.** For \(a=5s\), the identity \(\Phi_a(x)\Phi_a(-x)=\Phi_a(x^2)\) gives
\[
E(Y)^2-YO(Y)^2=\Phi_a(Y).
\]
Modulo any prime \(r\nmid a\), \(\Phi_a(Y)\) is squarefree because it divides \(Y^a-1\). A common factor of \(E\) and \(O\) modulo \(r\) would have its square dividing \(\Phi_a\), so they are coprime. By Frobenius, \(O(Y^r)\equiv O(Y)^r\) and \(E(Y^r)\equiv E(Y)^r\pmod r\). Thus both cross-gcds are already \(1\) modulo \(r\), **before stripping**. Each pair contains a monic polynomial, \(E(Y)\) or \(E(Y^r)\), so a nonconstant rational common factor would survive reduction. Stripping cannot introduce one.

This rules out the proposed mechanism for every fresh prime \(r\), not other ways the original sum might factor.
