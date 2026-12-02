**The length-28 necklace \(P=(SL)^2(LS)^2\), with \(S=100\) and \(L=1000\), is a counterexample.** Its reduced denominator has degree **at most 21**. The cancellation occurs in every root series separately, before summing over rotations. Its cyclic zero-run sequence is \(2,3,2,3,3,2,3,2\); the pair \(3,3\) occurs exactly once, so \(P\) is primitive.

**Exact certificate.** A reverse move from a partition with \(\ell\) parts chooses a part of size \(q\ge\ell-1\), removes it, increments the other parts, and appends \(q-\ell+1\) ones. The predecessor has exactly \(q\) parts. Thus equal-sized parts give one choice, and distinct sizes give distinct predecessors.

For a rotation \(b\) repeated to length \(m=28k\), original row \(i\) has size \(m-h\), where \(h=i-b_i\). Initially \(\ell=m-1+b_m\), so the first chosen height satisfies \(h\le2-b_m\). After \(t\) moves an untouched row has size \(m+t-h\); since the current length is the size chosen on the preceding move, the next height satisfies \(h\le h_{\rm prev}+2\). At fixed depth \(d\), chosen original heights are therefore at most \(2d\), while newly appended rows have size at most \(d\) and cannot meet the reverse-move threshold for sufficiently large \(m\). The limiting walk count is consequently an exact height-word count with capacities
\[
c_0=b_1,\qquad c_h=1-b_h+b_{h+1}\quad(h\ge1).
\]

Insert heights in increasing order. The slots for height \(h\) are after each occurrence of \(h-1\) or \(h-2\), plus the start if \(h\le2-b_m\). Into \(s\) slots one can insert \(j\le c_h\) identical copies with weight \(\binom{s+j-1}{j}x^j\); zero slots force \(j=0\). Deleting all copies of the largest height reverses this construction uniquely.

Cut at the first white bead of a tile, beyond the initial allowance. The last two capacities are \((0,1)\), so their usages are either \((0,0)\), permanently dead, or \((0,1)\), live. From the live state the insertion count gives:

| Tile | Capacities to next cut | Dead weight \(D\) | Live weight \(F\) |
|---|---|---|---|
| \(S\) | \(2,0,1\) | \(1+x+x^2\) | \(x^2+2x^3\) |
| \(L\) | \(1,2,0,1\) | \(1+2x+3x^2+3x^3\) | \(x^2+4x^3+6x^4\) |

Put \(U=SL,\ V=LS\). Both have live weight \(T=F_SF_L\), of degree 7. Their dead weights are \(E_U=D_S+F_SD_L\) and \(E_V=D_L+F_LD_S\). Every finite continuation eventually reaches a dead cut. Summing by the first period in which it does so gives the continuation series at the start of \(UUVV\):
\[
C=\frac{E_U+TE_U+T^2E_V+T^3E_V}{1-T^4}
  =\frac{E_U+T^2E_V}{(1-T)(1+T^2)}.
\]
Every rotation reaches this same aligned cut after finitely many heights, so its limiting reverse-walk series is \(g_b=A_b+B_bC\) for polynomials \(A_b,B_b\). At depth \(d\), reverse walks summed over roots count exactly the partitions of level **at most** \(d\): each has a unique \(d\)-th forward iterate. Hence \(H_P=(1-x)\sum_b g_b\). The explicit polynomial \((1-T)(1+T^2)\) clears its denominator and has degree \(7+14=21<28\). No fitted recurrence or assumption about the remaining poles is needed.

**Older literature and techniques, from memory.** I do not know an earlier source for this particular cancellation; the certificate above applies the proposed construction rather than attributing it to the literature.

- **Brandt, “Cycles of partitions” (1982)** gives the necklace–cycle correspondence. For enumerating the complementary-half candidates without rotational duplicates, **Fredricksen–Maiorana’s necklace construction (1978)** supplies canonical representatives; retain the full-period ones.
- **Stanley, *Enumerative Combinatorics*, vol. 1**, gives the transfer-matrix method; **Berstel–Reutenauer, *Rational Series and Their Languages* (1988)** gives the linear-representation viewpoint. For the second hypothesis the useful distinction is between a pole in a component and a pole in the sum. With \(g_b=A_b+B_bD/Q\), an irreducible \(f\mid Q\) with \(f\nmid (1-x)D\) loses multiplicity in the sum, but not in every root, if \(\sum_b B_b=0\bmod f\) while some \(B_b\ne0\bmod f\).
- **The polynomial Euclidean algorithm** suffices for the exceptional-gap family. Its proposed sieve follows from the exact identity
  \[
  (1-F_a)N=D_aQ-F_a^r\bigl[D_a(1-F_b)-D_b(1-F_a)\bigr].
  \]
  Thus a common irreducible factor of \(Q\) and the bracket certifies cancellation whenever it does not divide \(1-F_a\). For factors dividing \(1-F_a\), test \(N\) directly.
