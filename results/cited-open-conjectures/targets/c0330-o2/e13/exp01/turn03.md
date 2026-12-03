REPORT:

**The hypothesis holds.** For every \(s\ge4\),
\[
\operatorname{sat}(s+14,K_s\vee P_7)=\binom{s}{2}+14s+13.
\]
There is no counterexample at \((k,m)=(7,14)\). The computation rules out a strict improvement for all \(s\), not just up to a search cutoff. It does not settle the general conjecture.

**Path baseline.** Let \(T\) consist of two seven-vertex binary trees of depth two, joined by an edge between their roots. It has 13 edges and zero copies of \(P_7\). Across its 78 missing-edge repairs, the exact histogram `number of P₇ copies : number of repairs` was `{4:8, 8:8, 10:8, 12:4, 14:16, 16:2, 18:32}`, counting paths up to reversal. For the lower bound, enumeration of all unlabeled trees of orders 1 through 13 found only \(K_1,K_2\) internally \(P_7\)-saturated. A 14-vertex graph with at most 12 edges has at least two tree components; both would have to be internally saturated, but joining \(K_1\) or \(K_2\) to another such component cannot create \(P_7\). Thus the baseline is exactly 13, and \(K_s\vee T\) attains the displayed value.

**Degree reduction.** A strict improvement requires \(E=e(F)\ge79\) for \(F=\overline G\). At the least failing \(s\), \(F\) has no isolates by universal-vertex deletion and the known \(s=3\) case. At a minimum-degree vertex \(v\), put \(D=N_G(v)\), \(X=N_F(v)\), and \(t=|D|-s\). Repairing \(vx\) gives a common \(s\)-clique, so each \(A_x=N_F(x)\cap D\) lies in a size-\(t\) vertex cover of \(J=F[D]\). This rules out \(t<0\), and \(t=0\) would leave isolates in \(F\).

For \(t=1\) and empty \(J\), the edge budget forces the vertices with nonempty \(A_x\) into one tree on at most 12 vertices. Five representatives missing distinct vertices of \(D\) must be pairwise within distance two; the middle vertex of any distance-two pair must miss one of that pair’s two colors. Of 579,154 five-representative sets tested, 9,679 met the distance condition and **none** met the color condition. Nonempty \(J\) either forces an isolate or is a spanning star; all 45 spanning-star parameter pairs exceeded the degree-surplus budget, by at least 6.

For \(t=2\), \(|X|=11\). Fix a two-vertex cover of \(J\) and classify the remaining vertices by which cover vertices they meet. This enumeration is finite independently of \(s\): each cover vertex has degree at most 11, and at most \(\sum_x|A_x|\le22\) isolated vertices of \(J\) can be met from \(X\). The exact elimination counts were:

| Exclusion | Parameter tuples |
|---|---:|
| Edge budget or forced isolate | 13,822 |
| Two-edge \(J\): cycle components force one common profile \(A_x\), violating the degree cap | 61 |
| Multiple covers: required common clique exceeds surplus budget | 442 |
| Unique cover: surplus budget or forced-center contradiction | 577 |
| **Total / unexcluded** | **14,902 / 0** |

Hence \(t\ge3\), giving **\(\Delta(F)\le10\)**.

**Omission certificate.** Every repair of \(g\in E(F)\) omits a seven-set \(O\) avoiding its endpoints. After deleting \(g\), the surviving complement lies in \(\overline{P_7}\) plus \(s\) isolates, so \(e(F-O)\le16\). For two omissions at distance \(j=|O_1\setminus O_2|\), counting edges incident to their intersection, between their differences, and outside each omission gives slack at most
\[
10(7-j)+j^2+32-79=(j-5)^2-2.
\]
This excludes distances 4, 5 and 6. At distance 7 the cross block has at most two holes. All 1,226 hole patterns have at least 25 edges meeting both a full row and a full column. Repair one: its omission must meet both blocks, or a marked endpoint retains six neighbors, exceeding \(\Delta(\overline{P_7})=5\). The repair omission is therefore within distance 6, hence within 3, of both original omissions, contradicting their distance 7.

Fix an omission \(O\). An internal-edge repair shows that each internally incident vertex has at most eight outside neighbors; an incident-edge repair gives at most nine for a vertex with no internal neighbor. With total degree at most ten, each vertex contributes at most nine to \(E-e(F-O)\), counting internal edges half at each end. Thus **\(E\le16+7\cdot9=79\)**. Equality allows only the profiles \((d_{\rm in},d_{\rm out})=(2,8),(0,9)\).

Repairing an internal edge would leave its endpoints nonadjacent, each with at least \(8-3=5\) neighbors. None of the 32,768 subgraphs of \(\overline{P_7}\) has such a pair: only the two path endpoints can have degree five, and attaining five requires retaining their mutual edge. Thus \(O\) is independent and all seven vertices have degree nine. Repair an edge incident to \(O\). Its marked vertex needs three outside omissions to reach degree five, so exactly three anchor vertices survive. An unmarked survivor retains at least \(9-3=6\) neighbors. This last contradiction excludes equality at 79 and finishes the slice.
