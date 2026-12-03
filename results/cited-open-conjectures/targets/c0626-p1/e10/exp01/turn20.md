REPORT:

No counterexample in the proposed family. For cap-supported, zero-total \(T=U^2W\) in \(C_3^7\), with eight indexed pairs and fourteen distinct residual singletons, the **exact minimum is \(N_{15}(T)=2\)**. Thus the hypothesis that such a \(T\) can avoid a 15-term zero sum is ruled out.

After checking the cap condition and pruning cores that already force a 15-zero, 64 affine core classes remained. The exact exclusions were:

| Affine dimension of \(U\) | Cores | Decisive check |
|---|---:|---|
| 3–4 | 3, 26 | Full core layers excluded every quotient case, including all 10,852 marked profiles of the exceptional four-dimensional core. |
| 5 | 27 | Of 21,164 core–profile cases tested after quotient pruning, 417 passed the layer bounds and five passed the difference test. None of their 320 direction assignments fit the required subset sums into the missing core sums. |
| 6 | 7 | All \(7\cdot24=168\) core–profile cases failed. In the last case, with fiber sizes \(4,5,5\), all 35 surviving marked pairs of five-point sets left **no possible triple sum** for the four-point set. |
| 7 | 1 | Independent enumerations agreed on 208,964 marked triples and 1,504 survivors. After expanding by symmetry, only 180 ordered prefixes had eleven candidate points left. Each remaining compatibility graph admitted a proper coloring with at most ten colors after low-degree deletion, ruling out the required eleven-clique. |

**Sharp indexed control.** In the standard basis, take \(S\) to consist of fifteen zeros, two copies of \(e_1\), and one each of \(e_i,e_i+e_1\) for \(2\le i\le7\). Append \(e_1+\cdots+e_7=-\Sigma S\) to form \(T\). Its binary support is a cap and it has fourteen odd multiplicities. The unique indexed 15-zero in \(S\) takes all fifteen zeros; in \(T\) it gains exactly its complement. As a direct check of the proposed completion test, removing \(0,e_2,e_3\) from \(T\) gave \(N_{15}(R;0)=0\), the three corresponding \(N_{14}\) counts \((1,0,0)\), and \(|M|=486\).

Combined with the research log’s earlier exclusion through eleven odd multiplicities, the append-and-compress argument therefore excludes every length-29 avoider with at most thirteen odd multiplicities. Larger odd counts remain untested by this result; it does not establish \(s_{15}(C_3^7)=29\) or settle the general conjecture.
