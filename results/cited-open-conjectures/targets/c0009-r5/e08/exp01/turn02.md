REPORT: The four-block hypothesis is ruled out at both thresholds. No coloring of \(K_{24}\) for \(a=8\), or of \(K_{28}\) for \(a=9\), can avoid both forbidden graphs if its vertices partition into four consecutive red cliques. This supports Conjecture 4.7 within that family; it does not establish an unrestricted upper bound.

| \((a,N)\) | Profiles UNSAT, up to reversal | Models cut off by red paths | Path clauses added after initialization |
|---|---:|---:|---:|
| \((8,24)\) | 19 of 19 | 207 | 3,001 |
| \((9,28)\) | 19 of 19 | 144 | 3,585 |

The profiles exhaust the family: a red block of size at least \(a\) already contains the path, so the four deficits from \(a-1\) are nonnegative and sum to four. A blue monotone four-cycle must visit \(A,B,C,D\) in order. Thus making all \(AC\) and \(BD\) edges blue, and making an \(AD\) edge blue exactly when no blue \(A\!-\!B\!-\!C\!-\!D\) chain joins its endpoints, loses no avoiding coloring.

For both values of \(a\), the 13 profiles with an end block of size \(a-1\) were already UNSAT using the no-chain rule and red-path clauses confined to pairs of blocks. The other six were eliminated by finding red alternating paths in either orientation and requiring at least one edge of each detected path to be blue. No model survived, so there is no candidate with certificate \((0,0,0)\).
