REPORT:

**The cube-subgroup family determines exactly \(p+2\) directions.** It attains the gap \(\Delta=d-(p+1)=1\) for arbitrarily large primes, but no member is a counterexample to Conjecture 6.2.7.

For \(p=3h+1\), the nonzero cubes form a subgroup \(H\) of order \(h\). The set \(A=\{0\}\cup\bigcup_{i=1}^3 He_i\) has \(1+3h=p\) points and is nonplanar because it contains \(0,e_1,e_2,e_3\). Its exact direction certificate, normalized to first nonzero coordinate \(1\), is
\[
\{e_1,e_2,e_3\}\ \cup\ \{e_i-t e_j:1\le i<j\le3,\ t\in H\}.
\]
Indeed, a pair on distinct axes gives \(t=b/a\), and these ratios run through exactly \(H\). Different supports or ratios give different directions. Each axis direction occurs in \(\binom{h+1}{2}\) unordered pairs, and each mixed direction in exactly \(h\). Pair enumeration verified these multiplicities for all 21 eligible primes below 200, starting with \(p=7\), where \(A=\{0,\pm e_1,\pm e_2,\pm e_3\}\) gives nine directions.

The first nonzero moment is \(M_{A,h}=h\sum_iX_i^h\), since \(\sum_{t\in H}t^j=0\) for \(1\le j<h\). Thus \(r=h\) and \(e=r+d-p-1=h+1\). This degree is attained: \(U_i=X_i^{h+1}\) is not of the form \(U=qX\), yet \(X_i-tX_j\) divides \(U_i-tU_j\) for every \(t\in H\), because \(t^h=1\).

At \(p=2{,}147{,}483{,}647\), modular order tests certified \(H=\langle343\rangle\) of order \(715{,}827{,}882\). The certificate therefore gives **\(2{,}147{,}483{,}649\) directions** without enumerating pairs.
