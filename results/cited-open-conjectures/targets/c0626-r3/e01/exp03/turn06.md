REPORT:

**No counterexample was found.** At every exponent shown below, every allowed multiplicity profile of the prescribed length contains a \(5q\)-term zero sum. The searches were exhaustive over profiles, not samples.

| Family | Profile length | Exponents exhaustively ruled out | Profiles ruled out at \(q=9\) |
|---|---:|---|---:|
| \(C_q^5\oplus C_3^2\), one weighted diagonal | \(10q-1\) | \(q=3^a,\ 2\le a\le9\) | 92,598,792 |
| \(C_q^5\), two diagonals | \(10q-5\) | \(q=3^a,\ 2\le a\le7\) | 9,190,944,686 |

These are the relevant lengths: the abelian \(3\)-group Davenport formula gives \(D(G)=5q\) and \(5q-4\), respectively. Thus \(\lceil D(G)/q\rceil=5\) in both cases, and the tested length is exactly \(5q+D(G)-1\).

The exact test used the signed imbalance \(d_i\) in each direction \(v_i\). For any feasible \(d\) with \(\sum_i d_i v_i=0\), the attainable lengths run in steps of two from \(\sum_i|d_i|\) through \(L-\sum_i|A_i-B_i-d_i|\). The search ruled out whole boxes of profiles only when a witness remained attainable; it branched on multiplicities that could invalidate that witness.

The proposed one-term extension already fails at \(q=9\): take eight copies of each sign of every order-nine basis vector, two of each sign of each order-three basis vector, and one positive diagonal. In basis-then-diagonal order, \(d=(-1,-2,-4,-5,2,-1,1,1)\) sums to zero and gives every odd length from \(17\) through \(73\), including \(45\).

**Assessment:** Neither construction looks promising. The finite computations are consistent with the conjecture, but they do not settle larger powers, unrestricted sequences, or the conjecture itself.
