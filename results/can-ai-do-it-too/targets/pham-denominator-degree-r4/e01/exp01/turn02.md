REPORT:

**The conjecture is false.** Take \(S=100\), \(L=1000\), \(U=SL\), \(V=LS\), and \(P=UUVV\). Then \(|P|=28\), but the **reduced denominator degree of \(H_P\) is exactly 21**. The cyclic zero-run lengths are \(2,3,2,3,3,2,3,2\); the adjacent pair \(3,3\) occurs exactly once, so \(P\) is primitive.

**Exact count from the reverse rule.** From a partition of length \(\ell\), choosing a distinct part size \(q\ge\ell-1\) gives one predecessor, of length \(q\). For a root rotation \(b\) repeated to length \(m=28k\), give original row \(i\) height \(h=i-b_i\). Its size after \(t\) moves, if untouched, is \(m+t-h\). Thus the first chosen height satisfies \(h\le 2-b_{28}\), and each subsequent height is at most the previous height plus two. At fixed depth \(d\), chosen heights are at most \(2d\); newly created rows have size at most \(d\) and cannot be chosen for sufficiently large \(k\). The limiting walks therefore count height words with capacities \(c_0=b_1\) and \(c_h=1-b_h+b_{h+1}\) for \(h\ge1\), reading \(b\) periodically.

Insert heights in increasing order. If heights \(h-2,h-1\) were used \(a,b'\) times, there are \(s=a+b'+\mathbf1_{h\le2-b_{28}}\) slots: after those occurrences, or at the start when allowed. Inserting \(j\le c_h\) identical copies has weight \(\binom{s+j-1}{j}x^j\); zero slots force \(j=0\). Deleting the largest height recovers the prior word uniquely.

Beyond the initial allowance, cut at the first white bead of a tile. The last two usages are either \((0,0)\), permanently dead, or \((0,1)\), live. The insertion count from a live cut gives:

| Tile | Capacities to next cut | Dead weight \(D\) | Live weight \(F\) |
|---|---|---|---|
| \(S\) | \(2,0,1\) | \(1+x+x^2\) | \(x^2+2x^3\) |
| \(L\) | \(1,2,0,1\) | \(1+2x+3x^2+3x^3\) | \(x^2+4x^3+6x^4\) |

Both \(U\) and \(V\) have live weight \(T=F_SF_L=x^4+6x^5+14x^6+12x^7\). Their dead weights are \(E_U=D_S+F_SD_L\) and \(E_V=D_L+F_LD_S\). Summing by the first dead cut, the continuation at the start of \(UUVV\) is
\[
C=\frac{(1+T)E_U+T^2(1+T)E_V}{1-T^4}
=\frac{E_U+T^2E_V}{(1-T)(1+T^2)}.
\]
Every rotation reaches this aligned cut after a finite prefix. Thus \(Q=(1-T)(1+T^2)\), of degree 21, clears **each** root series before summation. Depth-\(d\) reverse walks summed over roots count exactly the partitions of level at most \(d\), since each has a unique \(d\)-th forward iterate. Multiplying the sum by \(1-x\) therefore gives \(H_P\).

Computing the prefix weights for all 28 rotations gives \(H_P=N/Q\), with \(\gcd(N,Q)=1\). The coefficients of \(N\), in ascending order, are
\[
(28,12,32,61,85,19,-139,-104,142,400,2124,7031,15479,25373,
36015,46052,39354,-4412,-66208,-86928,-41136,10784,14784,1152).
\]
Independent enumeration of actual partition predecessors for both \(P\) and \(P^2\) gave the same levels \(0\) through \(8\): \(28,12,32,61,113,199,357,653,1185\). The degree drop follows from the exact \(1+T\) cancellation, not from fitting those levels.
