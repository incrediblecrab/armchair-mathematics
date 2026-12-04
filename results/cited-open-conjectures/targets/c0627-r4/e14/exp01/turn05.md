REPORT:

Every length-68 sequence on exactly 16 distinct elements of \(C_9^4\) has a 36-term zero sum, using the established 13-triple exclusion. **This rules out the proposed counterexample family; it does not settle Conjecture 1.1.**

Grouping identical terms in triples either gives 13 triples or leaves exactly two copies on each of 16 carriers, with 12 triples. In the latter case the carrier residues form a 16-cap. Exact affine-frame enumeration found no cap of size 12 avoiding a squarefree zero-sum six. Moreover, all 104,088 frame-normalized six-free 10-caps admitted two disjoint zero-sum sixes when doubled. Thus the 32 reserves always supply **four disjoint residue-zero sixes**: take a squarefree six twice, then take two sixes from the doubled remaining ten.

Of 31,014 weight-12 markings on unweighted token-cap representatives, 30,521 missed zero in the twelve-token layer. Only three markings allowed carries avoiding completion for all subsets of the four sixes. They represent two weighted affine types. Encoding residues by \(x_0+3x_1+9x_2+27x_3\), the extension search gave:

| Twice-used tokens | Once-used tokens | Last extension level tested | Rejected there | Surviving 16-caps |
|---|---|---:|---:|---:|
| \(0,1,3,9,27\) | \(13,31\) | 10 carriers | 1,298 of 1,298 | 0 |
| \(0,1,3,9\) | \(27,28,30,36\) | 11 carriers | 259 of 259 | 0 |

The decisive constraint was already visible in a relation \(c\) and its negative. Write \(j(c)=\sum_i c_i/3\) using digits \(0,1,2\), and \(H_j=\mathbb F_3^4\setminus(\Sigma_{12-j}\cup\Sigma_{3-j})\). To avoid both 36- and nine-term zero sums, the two required carries must lie in \(H_{j(c)}\) and \(H_{j(-c)}\). Yet their sum is fixed at \(-\sum_{c_i\ne0}a_i\), independently of the lifts. Every remaining branch had a relation for which this fixed value lay outside the sum of those two sets. No branch reached the linear-map search.
