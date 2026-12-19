REPORT:

**No counterexample exists in the specified branch-exchange family.** Across all 200 rooted branch shapes of sizes 1–8 and all assembled orders 21–34, every nontrivial exchange had a nonzero stable-specialization difference. This rules out the proposed construction within those bounds, not Conjecture 2.11 in general.

| Exact screening result | Parameter choices |
|---|---:|
| Tested, up to row swap, column swap, and transposition | 197,793,845 |
| Determinant zero at \(q=3\bmod 65537\) | 2,983 |
| Also zero at \(q=2\bmod 1000000007\) | 0 |

The computation used the stable coloring sum directly. If \(F_T(q^k)\) counts colorings weighted by \(q\) with root color \(k\), define \(L(z^j)=(1-q^j)^{-1}\) for \(j\ge1\). Then \(H_T=L(F_T)-F_T\) excludes the parent’s color, \(F_T=z\prod_U H_U\) over child branches \(U\), and \(M_{AC}=L(zH_AH_C)\). The equal-central-color contribution cancels, so the difference tested was exactly \(M_{AC}M_{BD}-M_{AD}M_{BC}\).

Every denominator \(1-q^j\) used, \(1\le j\le17\), was invertible at both field points. Thus **one nonzero residue proves inequality over \(\mathbb Q(q)\)**. All 2,983 first-point ties were separated at the second point; their second residues had product \(871195370\bmod 1000000007\). No candidate remained, even before excluding caterpillars. Cases with \(A=B\) or \(C=D\) give isomorphic trees by construction.
