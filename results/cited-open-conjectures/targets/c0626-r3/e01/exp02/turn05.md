REPORT:

**The signed-cube/private-pair family gives no counterexample for any dyadic \(q\ge4\).** At cube multiplicity \(8(q-1)+1\), every profile reaches \((q,0,0,0)\), so every proposed sequence of length \(2D-1\) has a \(D\)-term zero sum. This rules out the hypothesis, not counterexamples outside this family.

| \(q\) | Required cube multiplicity | Target-omitting profiles | Target-omitting profiles one term short |
|---:|---:|---:|---:|
| 4 | 25 | 0 | 56 |
| 8 | 57 | 0 | 56 |
| 16 | 121 | 0 | 56 |

The one-term gap is sharp for every \(q\): set \(A_x=B_x=q-1\) at \(x=0,e_1,e_2,e_3\) and zero elsewhere. A target witness would require \(d_{e_i}\equiv0\pmod q\), hence \(d_{e_i}=0\). That leaves \(d_0\equiv q\pmod{2q}\), impossible since \(|d_0|<q\). At \(q=4\) this gives a **54-term** obstruction, but none of the **370,084,832** profiles at length 55 works.

**Certificate for larger exponents.** For \(Q=Kq\), floor-divide all 16 capacities by \(K\). Any witness at \(q\) scales by \(K\) to a witness at \(Q\). A critical profile at \(Q\) has floor-profile total at least \(\lceil(8Kq-7-16(K-1))/K\rceil\ge8q-15\). The search therefore retained only coarse omissions near the threshold; once the layer \(8q-7\) has no omissions, monotonicity excludes every higher layer.

The computation also certified whole sets of descendants at once. Write the four outside columns \(v_j=(1,x_j)\) in a unimodular basis of four cube columns. Match each outside column \(j\) to a distinct basis column \(i\) where its coefficient is \(\pm1\), checking from the coarse capacity bounds that every other basis coefficient can be cancelled for either sign of \(d_j\). If the target is omitted, this forces
\[
A_i+B_i+A_j+B_j\le2(Q-1):
\]
otherwise one sign of \(d_j\) allows the cancelling coefficient on \(i\) to wrap by \(Q\), giving exactly the target. Summing the four matched inequalities excludes a critical descendant. After exact reachability and this matching test, the numbers of unresolved symmetry classes at \(q=2,4,8,16\) were respectively **170, 18,639, 185, 0**. Thus the conclusion for higher powers is certified, not extrapolated.

Finally, reachability certifies the paper’s **exact length**: a witness \(d\) uses \(\sum_x|d_x|\) cube terms. Add \((D-\sum_x|d_x|)/2\) private pairs. This is a nonnegative integer and at most \(D/2\le(2q-3)(q-1)\), the available number of pairs. The resulting \(u\)-coordinate is \((D+\sum_xd_x)/2\equiv0\pmod q\); all other coordinates already vanish.
