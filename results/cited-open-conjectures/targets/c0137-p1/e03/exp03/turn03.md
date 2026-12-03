REPORT:

**No counterexample.** For all 23 admissible \(s\) in \(65\le s\le200\), the non-cyclotomic part of \(\Phi_{8s}+\Phi_{4\varphi(s)+1}\) is irreducible over \(\mathbb Q\). This rules out the proposed mechanism in **every factor degree** for these pairs, not just trace degrees \(1\)–\(8\).

For the starting pair \((680,257)\), exact division stripped only \(\Phi_3=x^2+x+1\), once. Write the quotient as \(x^{127}U(x+x^{-1})\). The irreducible factor degrees of \(U\) are \((26,101)\) modulo \(5\) and \((4,12,111)\) modulo \(7\). The only common subset sums are \(0\) and \(127\), so \(U\) is irreducible over \(\mathbb Q\). Its signs at \(-63/32\) and \(-62/32\) differ. For a real root \(r\) between them, \(r^2-4<0\), so \(x^2-rx+1\) is irreducible over the real field \(\mathbb Q(r)\). Thus the quotient itself is **irreducible of degree 254**.

The same certificate worked for all 11 composite \(s\). The table gives the complete stripping result, primes whose modular factor-degree subset sums certify trace irreducibility, and a sign-change interval \((j/32,(j+1)/32)\) for the residual trace.

| \(s\) | Stripped orders, each once | Residual trace degree | Certificate primes | \(j\) |
|---:|:---|---:|:---|---:|
| 65 | none | 96 | 5, 7 | −63 |
| 77 | 16, 48 | 108 | 3, 5 | −62 |
| 85 | 3 | 127 | 5, 7 | −63 |
| 93 | 16 | 116 | 3, 5 | −63 |
| 105 | none | 96 | 3, 5, 7 | −62 |
| 115 | 3, 32 | 167 | 7 | −62 |
| 129 | 16 | 164 | 7 | −55 |
| 133 | 16 | 212 | 3, 5, 11 | −63 |
| 145 | 3, 5, 15 | 217 | 5, 7, 11, 13 | −62 |
| 185 | none | 288 | 5, 7, 11 | −63 |
| 187 | 3 | 319 | 3, 7, 11, 17, 19 | −63 |

For the 12 prime \(s\), the hypothesis fails for a different reason: **there is no off-circle root at all**. In fact this holds for every odd prime \(s\) with \(p=4s-3\) prime, without the search cutoff. Put \(P=x^4-x+2\) and \(P^*=x^4P(1/x)\). The cyclotomic definitions give
\[
(x^4+1)(x-1)(\Phi_{8s}+\Phi_p)=x^pP^*-P.
\]
\(P\) has no zero in the closed unit disk: \(x-x^4=2\) there would require both \(x=1\) and \(x^4=-1\). Since \(|P^*/P|=1\) on the circle, the maximum-modulus principle gives \(|x^pP^*/P|<1\) inside. Reciprocity then puts every root of the sum on the circle. The sum is primitive with leading coefficient \(2\), so it has exactly one nonmonic irreducible factor; every monic irreducible factor is cyclotomic by Kronecker’s theorem. In the tested range, only \(\Phi_3\) stripped for \(s=71,89,101,113,131,149,191\); nothing stripped for \(s=79,103,109,151,193\).

The \(2^{256}\)-adic search found **no exact bounded divisor**. Its recurring quartic candidate for prime \(s\), \(2t^4-t^3-8t^2+t+10\), already fails at \(t=0\): \(10\nmid T(0)=2\). The evidence supports Nicol’s conjecture in this family; it does not decide the general statement.
