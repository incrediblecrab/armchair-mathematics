REPORT:

**Every odd-size quartic slice has four distinct negative zeros.** The separator hypothesis holds in the prefix \(\gamma\)-basis, and the separator does not depend on the suffix: **\(-1/4\) works for every nonzero state contribution.** This rules out a counterexample to Conjecture 5.1 for odd \(N\) and \(i=(N-9)/2\); it does not settle other degrees.

Write the slice as \((1+t)^4\Gamma(t/(1+t)^2)\), where \(\Gamma(w)=A+Bw+Cw^2\), and set \(L=16\Gamma(-1/4)=16A-4B+C\). The exact suffix computation gave:

| First block \(r\) of shortest suffix of size \(\ge12\) | Suffix cases | Zero rows | Nonzero rows | Minimum \(C\) on nonzero rows | Maximum \(L\) on nonzero rows |
|---|---:|---:|---:|---:|---:|
| \(r<12\), individual suffixes | 20,481 | 9,558 | 555,720 | 11,896 | −43,720 |
| \(r=12+2n\) or \(13+2n\), all \(n\ge0\), counted by family | 4,096 | 2,048 | 112,640 | 2,470 | −8,970 |

**How to reproduce the certificate.** Put \(p=x-1,\ q=y^2+z^2,\ s=yz\). Use prefix states \(p^a q^b s^c\) with \(a+b+c\le5\) and \(c\) of the prefix-size parity. Reachable prefixes have nonnegative coefficients in this basis by Lin–Ma’s Theorem 1.7 and \(x=1+p\). For each block \(r\), apply \([u^r]f(U,V,W)\), where \(U=x+uVW,\ V=y+uUW,\ W=z+uUV\). Truncation is exact: \(U-1,V^2+W^2,VW\) all have zero constant term in \(p,q,s\), so insertion cannot lower their total degree. After the suffix, the coefficients of \(p^0q^4s,\ p^0q^2s^3,\ p^0s^5\) are respectively \(A,B,C\).

Enumerate every tail \(\beta\) of size at most 11, including the empty tail, and prepend \(r\ge12-|\beta|\). For either unbounded parity family, each row entry is a polynomial in \(n\) of degree at most 15: for an orbit transition from \(y,z\)-exponents \(b,c\) to \(B',C'\), the determinant columns have degree bounds \((B'+C'-b-c)/2,\ B',\ C'\); extracting an output power \(p^{a'}\) adds at most \(a'\), with \(2a'+B'+C'\le10\). All forward differences of orders 0 through 15 at \(n=0\) were nonnegative for \(C\) and nonpositive for \(L\), with strict order-zero signs on every nonzero row. The Newton expansion therefore certifies **every** admissible integer, not just sampled block sizes. An independent transfer using univariate Lagrange inversion reproduced the table. These signs also certify pairwise overlap directly: every nonzero nonnegative mixture has \(C>0,\ L<0\), hence \(4\operatorname{disc}(\Gamma)=(2B-C)^2-CL>0\).

For \(N<12\), quartics occur only at \(N=9,11\). Across all 256 and 1,024 words respectively, the maximum \(L\) was \(-65\) and \(-6{,}105\), and the minimum discriminant was \(584\) and \(5{,}771{,}700\). The one-block words attain these bounds, with \((A,B,C)=(1,26,23)\) and \((165,2640,1815)\).

Finally, **\(A>0\) for every actual word**: take a nine-edge path, attach the remaining \(N-9\) vertices as children of its endpoint, and assign labels in sorted order down the path and then across those children. This tree has \(\mathrm{ee}=N-9\) and \(\mathrm{oe}=1\), so it contributes to the constant term of the requested slice. Thus \(\Gamma\) is positive at \(0\), negative at \(-1/4\), and positive toward \(-\infty\). Its two distinct negative roots each give a distinct negative reciprocal pair in \(t\).
