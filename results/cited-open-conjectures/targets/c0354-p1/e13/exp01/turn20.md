REPORT:

**No counterexample found.** At \((n,p,q)=(25,4,4)\), the partial-block cuts alone cannot rule out a strict winner, even with exact slice maxima on their right-hand sides. They do help as a sieve: combined with trace compatibility and nested slice cuts, they certified product optimality for **2,992 of the 3,403** slack-17 pairs \(2\le p\le q\le83\). The 411 survivors all have \(q\le47\), and only their zero-top branches remain unresolved.

**Exact certificate that the target cuts are insufficient.** Write \(L(m,r)=\sum_{j=0}^r\binom mj\). The radius-4 product has \(B=2L(12,4)^2=1,260,872\) sets. Delete its two unit-weight top traces. For \(0\le a,b\le4\), \(a+b<8\), the remaining layer counts are
\[
C_{ab}=2L(8,4-a)L(8,4-b).
\]
Increase only \(C_{4,0}\), from 326 to 329. The resulting integer vector has weight **\(1,260,873=B+1\)**. It passes all 224 proper fixed-pattern cuts even when every slice maximum is replaced by its *product lower bound*, making the cuts at least as restrictive as the true ones. The largest permitted increment to this entry was 4,262, attained at \((i,j,u,v)=(4,2,4,0)\): that row used 772 of 5,034 before the increment.

**The vector is not a family, even after rearranging every layer.** It retains \(C_{3,3}=162\). Exact enumeration of the 62 inner types and 105 maximal cliques in that layer showed that 162 is attained uniquely by the radius-4 product layer. With any actual product outsider present, the cap drops to 147. Without an outsider, \(C_{4,0}\le326\). Thus the extra three traces cannot be realized.

At the target, the **exact single-top maximum is \(B-1=1,260,871\)** in either orientation, attained by deleting the other top from the product. For zero tops, the strongest verified bracket was **\(1,260,870\le M_0\le1,431,145\)**. The lower endpoint is an actual family; the upper endpoint is not a construction.

The hypothesis is therefore **useful for pruning, but insufficient at the first test case**. The rectangle computation did not assume the missing historical residual list. Turn 19 wrote its exact duals and the 411-pair list to the run-local files `/tmp/nested-slice17-hzla9m5j/certificates.jsonl.gz` and `residual.json` in the same directory. The evidence favors the product; neither the target zero-top case nor the general conjecture is settled.
