REPORT:

The four-block hypothesis is **ruled out**. For every \(r=9a+7\), every four-block partition, and every admissible \(B\) and mark \(h\), the proposed sequence contains a zero-sum subsequence of length \(D=2r+1\). This family gives no counterexample; the general conjecture remains undecided by this test.

The exhaustive search gave the following counts. An *unmarked witness* is a \(D\)-term zero sum that omits the mark. The last two columns count pairs \((B,h)\) among matrices with no unmarked witness.

| Block sizes | Admissible \(B\) | \(B\) with no unmarked witness | Pairs surviving the cheap test | Pairs with \(N_D(S)=0\) |
|---|---:|---:|---:|---:|
| \((1,1,1,4)\) | 24,261,120 | 486 | 10,206 | 0 |
| \((1,1,2,3)\) | 24,564,384 | 90 | 3,402 | 0 |
| \((1,2,2,2)\) | 24,261,120 | 27 | 0 | 0 |
| \((1,3,3,3)\) | 28,697,814 | 27 | 0 | 0 |
| \((2,2,3,3)\) | 25,509,168 | 27 | 0 | 0 |

The exact test used the copy counts directly. For mark use \(z\in\{0,1\}\) and block \(f\)-count residues \(s\in\mathbb F_3^4\), set \(d=Bs+zh\). At each coordinate in block \(j\), choosing \(y\in\{0,1,2\}\) copies of \(f_i\) forces exactly \(x=(y-d_j)\bmod 3\) copies of \(e_i\). The search tracked \(\sum y\bmod 3\) and \(\sum(x+y)\) within each block. A witness exists exactly when the block residues equal \(s\) and the lengths sum to \(D-z\). This tests positivity of the paper’s **indexed** count: every feasible copy count has at least one indexed realization.

The five rows cover **all ranks in the hypothesis**, not just the ranks searched. Adding three coordinates to block \(j\) preserves admissibility because \(C\bmod 3\) is unchanged. It also extends any witness: at each new coordinate take \(y=(1-d_j)\bmod 3\) and \(x=2-y\). Then \(x-y+d_j=0\bmod 3\), the block’s \(f\)-count changes by \(3y\), and the length increases by six, exactly the increase in \(D\). Conversely, reduce each block size by threes to \(1,2,\) or \(3\). Since \(r\equiv1\bmod 3\), the sorted result is one of the last four rows or \((1,1,1,1)\). In the latter case \(r\ge7\), so one can retain a block of size four and use the first row.
