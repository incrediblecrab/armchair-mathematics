REPORT:

No counterexample in either family. For unordered equal-summand decompositions, the exact proportion certified as derangements by eigenvalue orbits of length \(m<d\le 2m\) has minimum **\(19/45\)** in \(\mathrm{PSU}_{2m}(2)\) and **\(17/35\)** in \(\mathrm{GL}_{2m}(2)=\mathrm{PSL}_{2m}(2)\), over all \(m\ge2\). Both minima occur at \(m=2\) and exceed \(89/325\). These are minima of the certificate, not necessarily of \(\delta\).

| Half-dimension \(m\) | Unitary, \(m<d<2m\) | Binary, \(m<d<2m\) | Additional mass at \(d=2m\), unitary / binary |
|---:|---:|---:|---:|
| 2 | \(2/9\) | \(2/7\) | \(1/5\) / \(1/5\) |
| 3 | \(21/55\) | \(61/155\) | \(1/7\) / \(1/7\) |
| 4 | \(1537/3311\) | \(13177/27559\) | \(2/17\) / \(2/17\) |

**Why the certificate counts derangements.** Put \(a=-2\) in the unitary case and \(a=2\) in the binary case. If an element preserves both halves, the eigenvalue multiset on each half is closed under \(x\mapsto x^a\); in the unitary case this uses nondegeneracy of each half. Neither half can contain an orbit of length \(d>m\). If the element exchanges the halves, its characteristic polynomial is \(\det(X^2I-AB)\) for its two off-diagonal blocks, so every root has even multiplicity. But a length-\(d\) orbit occurs with multiplicity one, since \(2d>2m\). This also makes the events for different long lengths disjoint. Quotienting by unitary scalars does not change the action or its derangement proportion.

**Exact computation.** Write \(N_e=|a^e-1|\). In a cyclic root group of order \(s\), the exact-period count is
\[
L_d(s)=\gcd(s,N_d)-\sum_{\substack{e\mid d\\e<d}}L_e(s).
\]
For \(d<2m\), the event has mass \(L_d(N_d)/(dN_d)\): there are \(L_d(N_d)/d\) orbit types, each block has centralizer of order \(N_d\), and the nonempty complement can realize every required unitary determinant equally often. At full degree the binary formula is unchanged. For the unitary formula use \(s=N_d/3\) and mass \(L_d(s)/(ds)\): the product of the orbit eigenvalues is \(x^{(1-(-2)^d)/3}\), so the determinant-one roots form exactly this subgroup. Direct orbit enumeration agreed with the recurrence through \(d=14\).

**All-parameter check.** For both maps, \(L_d(N_d)/N_d\ge4/5\) for \(d\ge4\). The exact-period counts at \(d=4,5,6\) are \(12,30,54\). For \(d\ge7\), shorter orbits contain at most \(S_d=\sum_{i=1}^{\lfloor d/2\rfloor}(2^i+1)\) roots: \(5S_7=85<127\), \(5S_8=170<255\), and \(S_{d+2}\le2S_d\). The open and closed harmonic sums over the long lengths both increase with \(m\). Thus for unitary \(m\ge5\) the open mass alone is at least \(\tfrac45\sum_{d=6}^{9}1/d=55/126>19/45\); for binary \(m\ge3\) the closed mass is at least \(\tfrac45\sum_{d=4}^{6}1/d=37/75>17/35\). The table settles the remaining cases.

The one correction to the proposed signal is that the **open** binary sum at \(m=2\) is \(2/7\), not greater than \(3/8\); including \(d=4\) restores that claim. The hypothesis succeeds as an exclusion for both families, without resolving Question 2.24 in general.
