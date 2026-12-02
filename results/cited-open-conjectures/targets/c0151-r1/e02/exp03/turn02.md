REPORT:

No counterexample exists in the proposed family. For every choice of six independent positive integer weights and common remainder weight \(z>0\), the switched rook blow-up \(G\) satisfies the exact certificate
\[
4n^2-9s^+(G)\ \ge\ 6H+(44a+8s)z+22z^2>0,
\]
where \(a=\sum_{i=2}^4p_i\) is the principal mass, \(s=\sum_{i=2}^4b_i\) is the satellite mass, and \(H=b_2b_3+b_2b_4+b_3b_4\). Exact enumeration gives 32 triangles and no \(K_4\) in the core. Positive independent-cell blow-ups preserve its clique number, so \(\omega(G)=3\) and this certifies (3) strictly.

To obtain the certificate, retain the six principal and satellite cells as \(F\), giving \((1,i)\) and \((i,i)\) the same color \(i\). Add the PSD Gram matrix \(C_{uv}=\mathbf1_{\mathrm{color}(u)=\mathrm{color}(v)}-1/3\) to \(A(F)\). Every corrected entry is \(2/3\) except those between distinct satellite cells, which are \(-1/3\). Thus eigenvalue monotonicity gives \(9s^+(F)\le 9\|A(F)+C\|_F^2=4(a+s)^2-6H\). Exact edge counting gives \(m(G)-m(F)=2az+4sz+21z^2\). Negative-eigenvalue interlacing then gives \(s^+(G)\le s^+(F)+2(m(G)-m(F))\), yielding the displayed certificate with \(n=a+s+10z\).

For an explicit check with all four diagonal weights distinct, take \(p=(9,8,7)\), \(b=(2,3,4)\), and \(z=1\). Rational root isolation of the integer weighted quotient gives
\[
\frac{561571}{1000}\le s^+(G)\le\frac{561572}{1000}<\frac{7396}{9}=\frac{4n^2}{9}.
\]
In the balanced profile \(p_i=t-b_i\) with \(b_i,z\) fixed, the gap \(4n^2/9-s^+(G)\) is \((68z/3)t+O(1)\): the ratio approaches equality from below. Unequal diagonal weights cannot produce a violation in this family; the unrestricted conjecture remains unresolved.
