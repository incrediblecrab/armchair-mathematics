REPORT:

**No counterexample.** All 36 independent power permutations passed in the specified \(A_{11}\) seed. Conditioning on the separator did mix rows with different modes: in **2,163,164** nonempty slices the contributing rows had no common mode. Nevertheless, every slice had interval support, and every consecutive positive triple \((L,C,R)\) satisfied \(C^2>LR\).

| Left direction | Nonempty slices | Slices with no common local mode | Positive triples | Maximum \(LR/C^2\) |
|---|---:|---:|---:|---:|
| \(p_{03}\) | 4,840,797 | 425,026 | 6,810,338 | \(5,958,481/10,562,500\) |
| \(p_{05}\) | 6,950,164 | 1,738,138 | 3,982,898 | \(459,232/1,256,641\) |

**Closest slice.** In local seed order \((p_{02},p_{03},p_{35},p_{05},p_{57})\), take powers \((2,1,3)\) of \((p_{14},p_{46},p_{16})\) on both sides. Fix left exponents \((-5,q,-3,2,-3)\), right exponents \((-5,-1,-3,2,-3)\), and total separator exponent \(K=3\). The complete nonzero row, independently reconstructed by Ptolemy, is
\[
(5,835,4910,12205,16250,12205,4910,835,5),\qquad q=-5,\ldots,3.
\]
Four local separator exponents contribute at the center \(q=-1\), where the exact margin is \(16250^2-12205^2=115{,}100{,}475>0\).

**Why the mixing did not cause a valley.** Write the local powers as \((i,j,h)\), the \(p_{03},p_{05}\) exponents as \(B,D\), and the \(p_{02},p_{57}\) exponents as \(-A,-k\). Ptolemy gives the local coefficient at separator exponent \(t\), when the \(p_{35}\) exponent is \(k-A-j\), as
\[
\binom{k}{t}H(w)\binom{A}{B+i+k-w},\qquad w=A-h+k-D-t,
\]
where
\[
H(w)=[U^AV^kX^w](1+U+UX)^i(1+X+XV)^j(1+V+VU)^h.
\]
All 128 nonempty \(H\)-rows were gapless and log-concave, as were all 387 right separator profiles after deduplication by translation and positive scale. Multiplying the local coefficient by the right profile \(R(K-t)\) and summing gives a convolution in either tested direction: with \(D\) fixed, sum over \(w\); with \(B\) fixed, sum over \(t\). In both cases the two sequences being convolved are gapless and log-concave.

This also covers the **entire specified seed** for these products: reflection covers the right directions, the separator direction is an ordinary convolution, and the relation \(\alpha_{35}=k-A-j\) forces slices in each remaining direction to be empty or singletons. The separator hypothesis is therefore ruled out for the stated powers and seed; the general seed-independence question remains open.
