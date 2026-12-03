REPORT: **No counterexample exists in the proposed four-row family.** The exact search ruled out every admissible start and stride at the five moduli below. The paper’s Lemmas 2.5 and 4.1 extend the exclusion to every \(n=3^a5^b\) with \(a,b\ge1\).

| \(n\) | Height-zero count profiles | Ordered length tuples tested | Unresolved |
|---:|---:|---:|---:|
| 15 | 52 | 2,240 | 0 |
| 45 | 376 | 60,720 | 0 |
| 75 | 932 | 281,200 | 0 |
| 135 | 3,076 | 1,640,160 | 0 |
| 225 | 8,576 | 7,593,600 | 0 |

Every length tuple admitted a height-zero profile using \(h\) points from a row of length \(L>n/3\) with \(h(L-h)\ge n-1\). That row must have unit stride: a nonunit has period at most \(n/3\). Its attainable index sums form \(h(L-h)+1\) consecutive integers, so its horizontal sums cover \(C_n\). Fixing the choices in the other rows, this row can therefore cancel their sum for **every** choice of starts.

**Why larger parameters cannot help.** For \(n\ge100\), if the longest row exceeds \(4n/5\), Lemma 4.1 rules out a set of size \(2n-1\) without an \(n\)-point zero sum, since every row has length below \(n\). Otherwise, delete \(\min(4,L)\) points from each row. The remaining height sequence has length \(n-1+s\), where \(s\ge n-16>4n/5\) and \(s<n\). No two heights have combined multiplicity \(2s\) or more, so Lemma 2.5 gives an \(n\)-point selection with height sum zero.

At least one row has \(L>n/3\), since the original lengths total \(2n-1\). If every such row supplied at most three selected points, the selection would have size at most \(3+3(n/3-4)<n\): each shorter row has at most \(n/3-4\) points left. Thus some long row supplies \(4\le h\le L-4\). In the original row, \(h(L-h)\ge4(L-4)\ge n-1\), giving the same horizontal cancellation as in the computation.

The only family members below \(100\) are the tested moduli \(15,45,75\). This closes the hypothesis, not the conjecture for unrestricted subsets.
