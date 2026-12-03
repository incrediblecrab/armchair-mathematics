REPORT:

**No counterexample exists at \((\nu,k)=(26,8)\).** Both rectangle branches are exhausted: neither a \(3\times7\) nor a \(5\times5\) rectangle with one missing edge can occur in a complement \(H\) satisfying the saturation requirements and \(\Delta(H)\le7\). This excludes \(\delta(G)\ge18\). Lemma 3.2 excludes degrees \(10\) through \(15\), so the conjectured restriction \(\delta(G)\in\{9,16,17\}\) holds at these parameters. The general conjecture remains open from this computation.

Every sixteen-set of \(G\) has minimum induced degree at least eight, hence a perfect matching. Thus every ten-set must have a perfect matching before deletion, and deleting each edge \(xy\) must destroy all perfect matchings on some ten-set containing \(x,y\). Enumerating its Tutte barrier sizes and component orders, including even components, gave exactly the two empty-barrier rectangle shapes. A nonempty barrier needs at least two common \(H\)-neighbors of \(x,y\); if there are exactly two, they must be adjacent. The resulting minimum numbers of distinct rectangle holes incident to a vertex of degree \(d=0,\ldots,7\) were respectively **25, 22, 18, 15, 11, 8, 4, 1**. In particular, some rectangle must occur; the holes need not form a matching.

**\(3\times7\) branch.** Let \(B\) be the seven-shore, \(v,w\) the two vertices seeing all of \(B\), and \(R\) the sixteen vertices outside the rectangle. Write \(c_y=|N_H(y)\cap B|\). Every \(y\in R\) with \(c_y<2\) needs a rectangle for \(vy\). Its core cannot use just two vertices of \(B\): each already sees \(v,w\), neither of which can be among its six required neighbors in \(N_H(y)\). The remaining cores need either four supporters seeing four vertices of \(B\), or two seeing six. Give those supporters weight one or two, respectively, so each hole needs four units. A vertex \(z\in R\) supplies at most \((7-c_z)(\mathbf1_{c_z\ge4}+\mathbf1_{c_z\ge6})\); the punctured three-shore vertex and punctured seven-shore vertex supply at most two and one more units, respectively. All other planted vertices supply zero. Among **9,346** sorted profiles with \(\sum_R c_y\le29\), the maximum capacity minus demand was **−5**.

**\(5\times5\) branch.** With \(3\times7\) excluded, choose an unpunctured vertex \(v\) of a planted \(5\times5\), and set \(D=N_H(v)\). Three other unpunctured shore-mates share five neighbors with \(v\), but at most two are adjacent to \(v\). Thus some nonneighbor has codegree at least five. Each rectangle hole at \(v\) needs four distinct supporters, each seeing at least four vertices of \(D\). I enumerated every unlabeled \(H[D]\) and every sorted outside-codegree profile satisfying the degree budget and the codegree-five condition. Supporters could serve multiple holes. For codegree-two nonneighbors, the computation allowed a nonempty barrier whenever the capacity of adjacent pairs in \(D\) permitted one.

| \(d_H(v)\) | Neighborhood shapes | Feasible shape/profile pairs | Maximum capacity minus demand |
|---:|---:|---:|---:|
| 5 | 34 | 19,421 | −32 |
| 6 | 156 | 253,310 | −17 |
| 7 | 1,044 | 2,840,648 | −3 |

Even the closest branch falls three supporter incidences short. These are exclusions by **necessary** conditions: no completion reaches the stage of testing individual ten-set matching counts.
