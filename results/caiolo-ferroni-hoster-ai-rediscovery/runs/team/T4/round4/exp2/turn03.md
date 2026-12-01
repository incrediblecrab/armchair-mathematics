REPORT:

**H2 is ruled out for every compatible packing, not just pairs and triples.** Every resulting gamma polynomial has one root below \(-1/2\) and one in \((-1/2,0)\). Thus every dual Chow polynomial in this family has five simple negative zeros: two reciprocal pairs and \(-1\).

Theorem 4.9 gives the baseline \(G_0(t)=316+9389t+16954t^2\). The 276 candidate flats form 20 symmetry orbits with 10 distinct merger corrections. The corrections are not proportional, but combining them barely reduced the minimum normalized discriminant:

| Mergers | Compatible labeled selections | Distinct \(G\) | Minimum \((b^2-4ac)/b^2\) |
|---:|---:|---:|---:|
| 0 | 1 | 1 | \(66723465/88153321\) |
| 1 | 276 | 10 | \(1912136/2528407\) |
| 2 | 26,105 | 40 | \(18252379/24145707\) |
| 3 | 1,281,688 | 101 | \(6153177/8144648\) |

**Exact all-packings certificate.** At \(u=-1/2\), the baseline satisfies \(4G_0(u)=-560\). The only positive correction is \(4\Delta_B(u)=26\), attained when \(B\) consists of the full \(K_4\) and \(U_{2,3}\) components plus two free points. All six such candidates contain the same rank-five flat \(F_* = E(K_4)\cup E(U_{2,3})\). Their total packing weight is therefore at most one, even in the fractional LP. Selecting any one attains the exact maximum \(G(-1/2)=(-560+26)/4=-267/2\).

To certify the endpoint signs, give \(F_*\) weight 15 and each of the other 321 rank-five flats weight 1. Write \(w(B)\) for the weight contained in \(B\). Across all 10 correction types, the exact coefficient checks give \(-\Delta a_B\le 5w(B)/6\) and \(-\Delta c_B\le49w(B)\). Compatible mergers share no rank-five flat, so their total weight is at most 336. Hence \(a\ge316-5(336)/6=36\) and \(c\ge16954-49(336)=490\). Together with the negative cut, these bounds prove the claimed root separation. This supports Conjecture 7.3 for the specified construction without settling it in general.
