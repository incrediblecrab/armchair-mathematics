REPORT:

**No nonexempt counterexample exists at \(n=38\) or \(n=43\).** At \(43\), every consecutive pair of displayed first-occurrence words differs in one bit, including both constant-endpoint steps. This verifies the stronger displayed claim, hence also adjacency in \(Q_{43}\). At \(38\), every failure follows a proper power of a primitive odd-weight word.

| \(n\) | Certified nonconstant minima | DAG nodes | Internal displayed failures | Endpoint distances, first / last |
|---:|---:|---:|---:|---:|
| 38 | 7,233,642,928 | 1,174,533 | 13,797 | 1 / 19 |
| 43 | 204,560,302,842 | 5,505,654 | 0 | 1 / 1 |

**Every failure at \(38\) has an explicit rank pair.** Let \(r\) be the minimum rotation rank of any primitive odd-weight 19-bit word \(u\). The displayed predecessor is \(u^2\), and the consecutive ranks are exactly
\[
a=(r+1)(2^{19}-1),\qquad b=(r+1)(2^{19}+1).
\]
These are all 13,797 internal failures, with no omissions or extra pairs. Each predecessor has least period 19; for root weights \(1,3,5,7,9,11,13,15,17\), the respective counts are \(1,51,612,2652,4862,3978,1428,204,9\). Both displayed and minimum rotational distance are 2 in every case. The first example is \(1{,}048{,}574\to1{,}048{,}578\), after \((0^{18}1)^2\). The sole remaining failure is the terminal step \((01)^{19}\to1^{38}\), at ranks \(109{,}951{,}162{,}777\to183{,}251{,}937{,}962\): least period 2, root weight 1, distance 19.

**Replay and certificate.** The self-contained Turn 3 block regenerates both DAGs and the per-failure rank logs. Its verifier checks rotation minimality independently of the builder: for a split \(AB\), the predicate \(\operatorname{rk}(AB)\le\operatorname{rk}(BA)\) is downward closed in \(\operatorname{rk}(A)\) and upward closed in \(\operatorname{rk}(B)\), so the worst prefix–suffix corner of each parity class suffices. The accepted counts match Burnside minus two. At each branch the verifier compares the greatest accepted left rank with the least accepted right rank, also checking shard boundaries and constants. This covers every consecutive pair; it leaves the conjectures at other lengths open.
