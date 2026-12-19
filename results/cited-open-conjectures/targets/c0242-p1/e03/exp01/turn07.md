REPORT:
**Exhaustive exclusion at \(n=8194\): \(\Delta(8194)\le 3\).** After fixing \(F(0)=0\) by complementation, the endpoint sieve left 16 complete profiles. All four integer window sums vanished only for the zero profile. This rules out a counterexample at this size, not at every \(n\).

The sieve processed every prime from 8191 down through 4099, retaining every pair of strip assignments that matched all four residues. The largest gap, \(5623\to5591\), increased the survivor count from 2 to 38,177; the next prime, 5581, reduced it to 2. At 4099 exactly two endpoint assignments remained: \(t=0\), with both blocks zero, and \(t=1\), with ones at the odd weights in \([0,4095]\) and the even weights in \([4099,8194]\). No reflection or tail condition was imposed.

**Exact integer check.** Let \((a,b,c)=(F(4096),F(4097),F(4098))\) be the three free bits and put \(U=\binom{8191}{4095}/2798251\). Across all 16 completions, the first window was
\[
S_0/U=2798251a-2796885b+2794155c-5592406t.
\]
It vanished only for the zero profile and for \((t,a,b,c)=(1,1,0,1)\). The latter had exact window vector
\[
(S_0,S_1,S_2,S_3)=U(0,-2798251,5595136,-8389291),
\]
so \(S_1=-\binom{8191}{4095}\ne0\). No nonconstant profile passed the deficit-four test.
