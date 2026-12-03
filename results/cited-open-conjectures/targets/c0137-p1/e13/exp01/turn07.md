REPORT:

**No counterexample to Nicol was found.** Using the supplied equal-totient bounds and the exact computations here, a distinct equal-totient pair cannot have a **monic integral** non-cyclotomic irreducible factor of degree 10. Thus this route to a counterexample is closed: any equal-totient split requires a monic integral factor of even degree at least 12. This does not prove Nicol’s conjecture.

**Reciprocal decics.** For \(D=\varphi(n)=\varphi(m)\ge342\), the bound \(M^{12}<32\) restricted the first five power sums to absolute values at most \(10,10,10,11,12\). Newton identities gave **44,485** reciprocal candidates. Exact Graeffe inequalities excluded 44,040; of the rest, 427 were reducible, two cyclotomic, and ten had a real root. Exactly six survived, in three pairs \(F(x),F(-x)\).

The table gives the first six descending coefficients of \(F\); reflect them about the middle coefficient to recover the decic. In each row, \(a_j\) is the coefficient of degree \(10-j\) after raising the roots to their \(q\)-th powers. The displayed integers satisfy \(|a_j|^5\ge\binom{10}{j}^5 2^q\), certifying \(M^5\ge2\) for both signs.

| First six coefficients of \(F\) | \((q,j,\lvert a_j\rvert)\) | Modular roots used for \(F(x),F(-x)\), respectively |
|---|---:|---:|
| \(1,-1,0,0,0,1\) | \(32,3,14970\) | \(163361582,\ 5042330\) |
| \(1,-1,0,1,0,0\) | \(32,2,5134\) | \(21828268,\ 231484561\) |
| \(1,0,1,-1,0,-1\) | \(64,2,3824053\) | \(498039216,\ 161928308\) |

All six roots are modulo \(1{,}000{,}000{,}007\). For each root \(r\), I computed \(\Phi_t(r)\) by multiplicative Möbius inversion of \(r^t-1\) and checked for opposite residues within each totient. There were **zero collisions** across all **599,327** unordered pairs with \(D<16384\), including 595,929 with \(D\ge342\). For \(D\ge16384\), the supplied bound gives \(K^{50}<2^D\): the endpoint ceilings for \(\log_2 K\) were 273 at \(D=16384\) and 601 at \(D=92160\), with one-step propagation verified exactly. The tail inequality has margin \(1+10303t+203t^2+t^3>0\) for \(D^{1/3}=101+t\). Hence \(2^D\le M^{5D}\le K^{50}<2^D\) excludes all six there.

**Nonreciprocal decics.** Smyth’s bound gives \(M>2^{2/5}\), so \(K^{25}<2^D\) suffices. For \(342\le D<8192\), the separation test passed for **234,335 of 236,744** pairs. For every remaining pair I verified an integer identity \(U\Phi_n+V\Phi_m=1\) and checked \(\lVert U-V\rVert_1^{25}<2^D\). The smallest margin \(D-\lceil\log_2(\lVert U-V\rVert_1^{25})\rceil\) was **20**, at \((884,1680)\), with \(D=384\) and norm \(23915\). No pair remained unresolved. The large-\(D\) bound covers \(D\ge8192\).

**Why “monic integral” matters.** Below \(D=342\), exact stripping with multiplicity on all 3,398 pairs left 85 constants and exactly four degree-10 remainders, at \((13,21),(13,42),(21,26),(26,42)\). All four were primitive, irreducible, and had leading coefficient **2**. Together with the supplied irreducibility check for all 3,313 nonconstant remainders in this range, this excludes a monic integral decic here as well.

If “monic factor” instead allows arbitrary rational coefficients, **the hypothesis as literally phrased is false, but Nicol is not contradicted**. An exact example is
\[
\Phi_{13}(x)+\Phi_{21}(x)=(x^2+1)R(x),\qquad
R(x)=2x^{10}-x^8+2x^7+x^6-x^5+x^4+2x^3-x^2+2.
\]
Indeed \(R=x^5G(x+x^{-1})\), where \(G(y)=2y^5-11y^3+2y^2+14y-5\). Modulo 3, \(y^{243}\equiv y\pmod G\) and \(\gcd(G,y^3-y)=1\), certifying quintic irreducibility. Since \(G(-2)=-1\) and \(G(2)=7\), a real embedding sends \(y^2-4\) to a negative number; adjoining \(x\) therefore doubles the degree to 10. Thus \(R\) is irreducible and, being primitive and nonmonic, non-cyclotomic. Removing \(\Phi_4=x^2+1\) once leaves exactly \(R\). Its rational associate \(R/2\) is monic, but there are **not** two positive-degree factors of the remainder.
