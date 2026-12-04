REPORT: No counterexample was found. The exact searches rule out the prescribed planted cube and the tagged ternary grid for every \(q=3^a\ge9\). The unrestricted cube and the larger dyadic grids remain unresolved. All results below assume each cell multiplicity is less than \(q\).

| Grid | Exact result |
|---|---|
| Planted binary cube in \(C_q^4\) | Every prescribed matrix of length \(8q-4\) has \(N_{4q}>0\). At \(q=9\), the cut-based SAT search ruled out avoidance even at length **62**, six below the required 68. |
| Unrestricted binary cube in \(C_q^4\) | At \(q=9\), all **102,960** extreme matrices (365 symmetry classes) had a 36-term zero sum. Each witness extends to the corresponding extreme matrix at every larger admissible \(q\). The search over all length-68 matrices did **not** finish. |
| Dyadic grid in \((C_q\oplus C_{q/2})^2\) | Avoidance at length \(6q-4\) was ruled out for \(q=4,8,16\), at lengths **20, 44, 92**, respectively. There was a genuine \(q=8\) near miss with \(N_{24}=0\): the matrix with successive rows \((3,7,2),(0, error)\) is **not** needed to infer the bound; the verified rows were \((3,7,2),(0,7,0),(0,7,0),(3,7,1)\), in row order \(00,01,10,11\) and column order \(00,10,01\). Its length is **37**, not 44. |
| Tagged ternary grid in \(C_q^5\oplus C_3^2\) | Every length-\(10q-1\) matrix has \(N_{5q}>0\), for **any fixed pair of tags per cell**. The all-zero cell residue pattern already suffices; the other 80 kernel patterns are unnecessary. |

The all-exponent conclusions follow by integer scaling. For the planted cube, write \(q=9d\) and round each capacity down after division by \(d\). The five planted entries divide exactly, so the rounded total is at least \(61+\lceil7/d\rceil\ge62\). Trim only free cells to length 62, apply the exact \(q=9\) result, and multiply the selected counts by \(d\). This gives \(4q\) terms with every coordinate sum divisible by \(q\), without needing to extend the planted block.

For the ternary grid, use \((b,d)=(3,3)\) at \(q=9\), and \((b,d)=(9,q/9)\) thereafter. The rounded capacities \(\lfloor M/d\rfloor\) can be trimmed to total 22 or 79, respectively. Exhaustive integral-flow cuts found a \(5b\)-term selection with all margins divisible by \(b\) in **78 of 78** and **20,567,196 of 20,567,196** labeled boundary matrices. Multiplication by \(d\) makes the margins divisible by \(q\) and kills both tags because \(3\mid d\).

Thus the planting and tagging mechanisms are ruled out as sources of a counterexample under these capacity bounds. The remaining searches provide no evidence against the conjecture, but they do not prove it.
