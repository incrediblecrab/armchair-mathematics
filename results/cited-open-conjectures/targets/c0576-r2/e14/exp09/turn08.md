REPORT:

**No counterexample.** For the single-pentad split, the exact interval bounds exclude \(Q<0\) for every allowed height assignment at \(5\le a\le9\), without assuming old nefness or requiring \(V>0\). They also exclude every assignment invariant under the order-12 stabilizer of \((H,R)\) through \(a=12\). Asymmetric assignments at \(a=10,11,12\) remain open.

| Certified lower bound on relaxed \(Q\) | \(a=5\) | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| All nef assignments in the slice | 0 | 3 | 6 | 2 | 1 | open | open | open |
| Stabilizer-invariant nef assignments | 0 | 3 | 12 | 26 | 60 | 77 | 143 | 93 |

**The zero at \(a=5\) is attained with positive volume.** To rebuild it, use bits \(0,\ldots,10\). The old pentads are the cyclic shifts of masks \(47,115,155,213,233,331\). Replace \(H=47\) by its five four-subsets and take \(R=7\). Writing \(h_S=\alpha-\sum_{F\supseteq S}x_F\), set
\[
D=3h_7+h_{15}+h_{39}.
\]
Each \(h_S\) has an explicit witness on every interval \([P,B]\): put one unit on any element of \(S\setminus P\) if \(S\subseteq B\) but \(S\nsubseteq P\), and use zero mass otherwise. The independent simplicial Chow and LLPP computations give **\(V=14+72+108=194,\ Q=0\)**. The old row had \((V,Q)=(0,-3)\): it misses the proposed Euler cutoff by one.

The jump \((194,3)\) was confirmed, but the numerical filter alone admitted false positives. Of 304 uniform-outside rows, 20 passed the old filter. Only two passed the pair-to-top triple-demand cut: both had \(a=6\), outside triples zero, and unchanged pentads uniformly \(b=0\) or \(1\), giving relaxed \((V,Q)=(28,-6)\) or \((287,-3)\), respectively. **Both fail the same interval \([3,391]\):** its three singleton extensions demand at least \(3,0,0\), but the total available is \(b<3\).

For asymmetric rows, charging Euler losses to interval-witness masses closed all but one branch at \(a=9\). In that branch an unchanged pentad through \(R\) has height seven. Grouping losses by its nine triples other than \(R\) and enumerating their \(4^9\) height tuples bounded the loss by \(20\) against a fixed contribution of \(34\), so \(Q\ge14\). The corresponding height-\((a-2)\) branch gives \(Q\ge31,47,83\) at \(a=10,11,12\). The evidence favors the conjecture on this split; no negative row has both positive volume and all-interval witnesses.
