REPORT:
**No counterexample from this test.** At \((p,g)=(5,22)\), the separating contribution has valuation **exactly \(-6\)** in the original equation and after either one or two replacements. No individual split term has valuation below \(-6\), so cancellation is not hiding a term at the proposed threshold of \(-11\).

String reduction followed by exact DVV recursion gives:

| \(j\) | \(B_j=\langle\tau_0\tau_7^j\tau_{12}^2\rangle_{8+2j}\) | \(\nu_5(B_j)\) |
|---:|---|---:|
| 0 | `506527379/2452125758835916800` | −2 |
| 1 | `34668206720597/9139216945873158144000` | −3 |
| 2 | `1184964431431791207529/5269453149783762030034944000` | −3 |
| 3 | `348124386804920840529110107/10117350047584823097667092480000` | −4 |

For \(r\) replacements, let \((a,b,c)\) count the sixes, sevens and twelves on the lower-genus side. Dimension forces \(c=2-a\) and \(h=8-2a+2b\). Both genera are even and sum to \(22\), so taking \(h<11\) counts each unordered split once. Its labelled multiplicity is \(\binom ra\binom{3+r}b\binom{4-r}c\). Below, multiplicities are grouped by increasing \(a\), then ordered by increasing \(b\) within each group.

| \(r\) | Split multiplicities | Exact separating sum \(S_r\) | \(\nu_5(S_r)\) |
|---:|---|---|---:|
| 0 | `(6,18)` | `6729719201707680030585596919363487/116028554970777153963910536797187370647552000000` | −6 |
| 1 | `(3,12); (3,12,18)` | `4737846719159127645440466681878804143757/2210988575276475767201184117857514896228352000000` | −6 |
| 2 | `(1,5); (4,20,40); (1,5,10,10)` | `182762412599323505237403215866280306047771/429484960232415650194480209374031642624000000` | −6 |

Thus neither replacement moves the separating sum closer to the threshold. This rules out the proposed separating-term signal in all three equations; it does not determine \(\nu_5(D_{22})\).
