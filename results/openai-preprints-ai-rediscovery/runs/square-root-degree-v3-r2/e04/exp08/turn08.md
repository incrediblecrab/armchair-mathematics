REPORT:

**Neither `answer_P` nor `answer_notP` was proved.** The exact profile search narrowed the minimum possible arity of an odd degree-≤7 function with singleton sum \(>\sqrt7\) to **\(16\) through \(56\), or \(59\)**. In particular, no profile survives at \(n=15\), even before the proposed orthogonal-array test. At \(n=16\), 57 profiles survive the strongest completed test: 43 with singleton sum \(85/32\) and 14 with \(86/32\). None was reconstructed as a Boolean function.

**Corner integrality.** Write \(H(t)=\sum_{j=1,3,5,7}A_jt^j\), where \(A_j\) is the signed level sum at the chosen corner. Let \(e=H(1)\), and let \(N_d\) count points at distance \(d\) whose value differs from \(e\). Independently flipping each bit with probability \(z\) gives
\[
H(1-2z)=e\left(1-2\sum_d N_dz^d(1-z)^{n-d}\right).
\]
Comparing the first three coefficients gives
\[
H'=eN_1,\qquad H''=e((n-1)N_1-N_2),\qquad
\tfrac23H'''=e\left(N_3-(n-2)N_2+\tbinom{n-1}{2}N_1\right)
\]
at \(1\). Checking the four monomials gives the requested identity
\[
k:=32A_1=70H-38H'+8H''-\tfrac23H'''\in\mathbb Z.
\]
Thus winning means \(k\ge85\). The entire scaled profile \(a=(k,p,q,s)=32(A_1,A_3,A_5,A_7)\) is determined by \(k,e,N_1,N_2\):
\[
p=4(H''-11H'+35e)-3k,\quad q=-8(H''-9H'+21e)+3k,\quad s=32e-k-p-q.
\]
The enumeration retained only integral counts in \([0,\binom nd]\) at every layer, using
\[
64N_d=32\tbinom nd-e\sum_j a_jK_d(j),\qquad
K_d(j)=\sum_i(-1)^i\tbinom ji\tbinom{n-j}{d-i}.
\]

**Minimum-arity folds.** Put \(D=k-84\), \(b_i=\widehat f(\{i\})\), and \(T_{ij}=\sum_{v\notin\{i,j\}}\widehat f(\{i,j,v\})\). The two pair folds have singleton sums \(A_1+T_{ij}\) and \(A_1-2b_i-T_{ij}\), taking \(i\) as the replaced coordinate. Both must lose, so
\[
D-64b_i\le32T_{ij}\le-D.
\]
Consequently \(32b_i\ge D\), hence \((n-1)D\le84\) and \(n\le85\).

For a uniform matching of \(r\) positive pairs, the expected folded singleton sum, scaled by 32, is
\[
\sum_{j=2h+1} a_j\,\frac{j\binom rh}{\binom n{2h}}.
\]
A contributing monomial must contain \(h\) whole pairs and one further coordinate. With \(\ell\) opposite-sign pairs, the multiplier instead has numerator
\[
\sum_i(-1)^i\binom{\ell}{i}\binom{r-\ell}{h-i}\bigl(n-2\ell-2(h-i)\bigr)
\]
over denominator \(\binom nj\): \(i\) counts the whole opposite-sign pairs, and the final factor sums the signs of the possible remaining coordinate. For independent uniform assignment to \(m<n\) buckets, the multiplier is the probability of one odd bucket after \(j\) throws. This was computed by the walk from zero with transitions \(u\to u+1,u-1\) of probabilities \((m-u)/m,u/m\).

Each absolute expectation was bounded by the smaller-arity cap. Recursive screening gave valid caps, in units of \(1/32\), of
\[
32,32,48,48,60,60,70,70,70,70,76,78,79,83,84
\]
for arities \(1\) through \(15\), respectively. These are upper bounds, not asserted optima. The initial bound was \(32\,\mathbb E|\sum_i X_i|\); with preceding cap \(c\), the pair argument also bounds \(k\le\lfloor nc/(n-1)\rfloor\). For larger proper folds the minimum-winner hypothesis gives cap 84.

**Exact screening results.** Matching and random-bucket tests left 224,802 minimum-winner profiles across all arities. Two necessary Boolean conditions reduced this to 127,641:

- **Integer Parseval energy:** \(64\widehat f(S)\) is integral. Indeed, the \(0/1\)-input expansion of \((1-f)/2\) has integer coefficients by finite differences and degree at most seven; substituting \((1-x_i)/2\) gives the claimed denominator for \(f\). The squared integer coefficients sum to 4096. At level \(j\) they sum to \(2a_j\), so their minimum possible energy is obtained by distributing this total as evenly as possible among \(\binom nj\) integers. This left 132,407 profiles.
- **Pair-row constraints:** Set \(d_i=64b_i-2D\) and \(h_{ij}=-D-32T_{ij}\). Fold integrality makes \(h_{ij}\) integral, with \(0\le h_{ij}\le\min(d_i,d_j)\). The corner formula gives \(p\equiv-3k\bmod4\); subtracting it at adjacent corners gives \(\sum_{j\ne i}h_{ij}\equiv3(64b_i)-(n-1)D\bmod4\). In particular, a zero \(d_i\) requires \(4\mid(7-n)D\). The excess total is \(E=\sum_i d_i=2k-2nD\), and the ordered edge total is \(H=-6p-n(n-1)D\). If \(m>0\) vertices have positive excess and \(r=E\bmod m\), then \(H\le(m-1)E-r(m-r)\): sum \(2\min(d_i,d_j)=d_i+d_j-|d_i-d_j|\) over positive pairs and minimize the differences by equalizing. Testing the possible \(m\), including their minimum singleton energy, left the stated 127,641.

No profile remained at \(n\le15\), \(n=57,58\), or \(60\le n\le85\); precisely 22 remained at \(n=59\). Uniform random buckets removed nothing beyond the positive matching tests. One exceptional signed bucket, and two exceptional signed buckets through \(n=25\), also removed nothing after the energy and row tests.

**First reconstruction target.** At \(n=16\) the aggregate tests left 64 profiles. A separate adjacent-corner test used the fact that, if \(u_i\) is the profile after flipping bit \(i\), then \(\sum_i(a-u_i)=(2j a_j)_j\). Candidate neighbors had to satisfy the pair-row bounds and integral Boolean layer counts on the face fixing \(i\). A convex-hull exclusion was accepted only when an integer separating vector was checked against every candidate row. This lowered the arity-15 cap to 83 and left the 57 arity-16 profiles reported above. Checking consistency with both signs of an anchored pair fold removed no more there; that run timed out at arity 17.

One surviving reconstruction target is \(a=(85,-199,255,-173)\), with \(e=-1\), \(N_1=14\), and \(N_2=105\). It passes necessary tests, not a realizability test. Distinguishing such profiles from actual Boolean tables is the remaining obstacle for this line; the computations do not control arbitrary degree.
