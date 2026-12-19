REPORT:

**No counterexample.** At \(q=8,r=6,k=7\), all 4,096 starting shear tables have \(N_8=0\), but every one has \(N_{56}>0\). Allowing arbitrary right translations in each row does not change that conclusion.

| Family | Parameter choices | Minimum indexed \(N_{56}\) | Maximum indexed \(N_{56}\) |
|---|---:|---:|---:|
| Starting shears | 4,096 | 11,784,126,288,799,057,459,049 | 73,998,512,231,689,772,139,413 |
| Shears with effective row translation | 2,097,152 | 3,998,425,343,773,493,029,222 | 123,796,312,346,366,859,995,026 |

**Certificate for the translated minimum.** Use the stated 14-cell support with seven copies per cell, shears \((0,0,1,2,1)\), and add \((2,3,1)\) to the right label in zero-based row 1. Select the following multiplicities, in increasing column order within each row:
\[
(0,1,7),\quad(2,7,7),\quad(0,7,7,2),\quad(1,7),\quad(5,3).
\]
The row totals are \((8,16,16,8,8)\), and the six integer coordinate sums are \((32,32,40,104,112,144)\). This is a 56-term zero sum. This profile alone contributes \(\prod_{ij}\binom7{x_{ij}}=15,882,615\) indexed witnesses; the table gives the full count.

The decisive margin layer was \(\lambda=0\): every row total is divisible by eight, so every witness in that layer survives **every** row translation. Its smallest indexed subtotal over the 4,096 shears was \(666,096,418,537,718,501,102\). The full counts used all admissible margins, with finite-field Fourier inversion and exact CRT reconstruction. The 512 translations per shear exhaust the possibilities because translations \(v_i\) affect layer \(\lambda\) only through \(\lambda(-v_0+v_1+v_2+v_3-2v_4)\).

The independent-frame check also found an even-multiplicity, \(\lambda=0\) witness for every lift of row shapes \((2,2,3,3,4)\) and \((2,3,3,3,3)\) with right labels distinct modulo two within each row. Of 10,976 and 1,470 parity frames respectively, the binary selection test left 84 and 28; each remainder was one symmetry orbit, with **zero failures** among \(8^6\) normalized lifts per representative.

The shear and frame hypothesis is therefore ruled out as a source of counterexamples. These computations do not decide Conjecture 1.1 in general.
