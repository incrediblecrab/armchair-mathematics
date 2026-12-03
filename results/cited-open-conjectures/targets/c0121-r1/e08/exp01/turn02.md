REPORT:

No counterexample: the specified \(A_4\) slice is log-concave and unimodal for **every** \(a,b,c,d\ge0\). Its midpoint ratio has infimum \(8\), whereas a log-concavity failure would require a ratio below \(1\). This rules out the proposed slice, not other slices or seeds.

For \(M=p_{13}^a p_{35}^b p_{15}^c p_{16}^d\) in the seed \((A,B,C,z)=(p_{02},p_{24},p_{04},p_{05})\), fix \((\alpha_A,\alpha_C,\alpha_z)=(b-2,2-b-c-d,1-d)\). Write \(g=c+d\) and \(s=b+g-2\). The full row at \(B\)-exponents \(-a-b,-a-b+1,-a-b+2\) is
\[
(L,D,R)=\left((a+b)g,\ d\big[ag+(a+b)s\big],\ \binom d2 a s\right),
\]
and is zero elsewhere. Indeed, the required numerator \(A\)-degree forces exactly two slots not to supply \(A\). If \(i\) of those supply \(B\), the required \(C\)-degree forces exactly \(i\) other slots to supply \(AC\). Thus \(i=0,1,2\) exhausts the row; counting choices with exactly one \(z\) gives the displayed coefficients.

When \(LR>0\), necessarily \(d\ge2\), and the exact certificate is
\[
D^2-\frac{8d}{d-1}LR
=d^2\big[ag-(a+b)s\big]^2.
\]
Thus \(D^2/(LR)\ge 8d/(d-1)>8\). When \(LR=0\), the support is empty or consists of at most two consecutive positions. Both properties therefore hold in every case. The bound is sharp even with all four powers positive: \((a,b,c,d)=(m,1,1,m)\), \(m\ge2\), makes the square vanish, giving ratio exactly \(8m/(m-1)\).

Independent coefficient extraction from the Ptolemy expansions matched the formula on all **28,561** tuples in \(\{0,\ldots,12\}^4\). Of these, 22,296 had both endpoints positive. The smallest observed ratio was \(96/11\), attained at \((11,1,0,12)\) by the full row \((144,3168,7986)\).
