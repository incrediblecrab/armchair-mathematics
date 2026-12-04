REPORT:

Neither `answer_P` nor `answer_notP` is established. I found a counterexample to a **local integrated witness bound**, not to the proposed comparison \(p\,\mathbb E\alpha(G_p)\le C_4\alpha(G)\). In regular \(K_4\)-free graphs, retained critical edges having the **same singleton common neighborhood** can contribute an unbounded amount to \(p\,\mathbb E\alpha(G_p)\), even after integration rather than pointwise differentiation. I used the concrete rate \(p=D^{-1/2}\).

**Blow-up test.** Let \(H\) have \(m>0\) vertices and independence number \(A\), and let \(G\) be its balanced independent \(b\)-blow-up, \(b\ge1\). For every \(0<p\le1\),
\[
\frac{p\,\mathbb E\alpha(G_p)}{\alpha(G)}
\le p+\frac{2}{b}\log\frac{em}{A}.
\]
Thus logarithmically thick blow-ups satisfy the comparison regardless of clique number, with no restriction on the size of the base graph relative to \(1/p\).

To prove this, fix \(S\subseteq V(G)\) of size \(s\). Pick one representative uniformly and independently from each cluster, and let \(T\subseteq V(H)\) consist of clusters whose representative lies in \(S\). Then \(\mathbb E|T|=s/b\) and \(\mathbb E e_H(T)=e_G(S)/b^2\). The elementary independence bound \(2e_H(T)\ge |T|^2/A-|T|\) follows by taking the vertices preceding all their neighbors in a random ordering and applying Cauchy–Schwarz. Consequently,
\[
2e_G(S)\ge s^2/A-bs.
\]
Now choose a maximum independent set \(I\) of \(G_p\) with deterministic tie-breaking, and put \(a=\mathbb E|I|\). Since \(\Pr(I=S)\le \exp(-p e_G(S))\), its entropy in nats satisfies
\[
H(I)\ge p\,\mathbb E e_G(I)\ge \tfrac p2(a^2/A-ba).
\]
On the other hand, subadditivity over the \(bm\) indicator bits, concavity of binary entropy, and \(h(x)\le x\log(e/x)\) give \(H(I)\le a\log(ebm/a)\). Divide by \(a\) and use \(a\ge\alpha(G)=bA\) to get the claimed bound.

**Triangle-rich overlay test.** At \(p=D^{-1/2}\), the comparison also holds for \(G=H\cup J\) whenever \(H\) is triangle-free, \(J\) is \(h\)-colorable, and \(G\) has maximum degree at most \(D\ge2\):
\[
p\,\mathbb E\alpha(G_p)\le 769h\,\alpha(G).
\]
This covers, for example, the Cartesian product of a regular triangle-free graph of degree \(d\) with \(K_{s,s,s}\). The second factor supplies \(s^2\) triangles through every vertex, of order \(D^2\) when \(s=d\).

Here are the details using the logged triangle-free constant \(1/192\). Write \(A=\alpha(H)\), assume \(D\ge4\), and consider an \(s\)-set with \(s\ge768A/p\). Its average degree \(d_S\) in \(H\) is at least \(s/A-1\ge1/p\ge2\). Applying the triangle-free bound inside this set gives
\[
e_H(S)\ge \frac{s^2\log(1/p)}{384A}.
\]
Writing \(N=|V(G)|\), we have \(N\le(D+1)A\), so \(eN/s\le1/p\) at this threshold. The expected number of independent \(s\)-sets in \(H_p\) is therefore at most
\[
(eN/s)^s\exp\!\left(-\frac{ps^2\log(1/p)}{384A}\right)\le p^s.
\]
Summing the tail gives \(\mathbb E\alpha(H_p)\le768A/p+1\) for nonempty \(H\). For \(D<4\), just use \(N\le(D+1)A\). Finally \(G_p\) contains a coupled \(H_p\), and the largest \(J\)-color class in a maximum independent set of \(H\) gives \(A\le h\alpha(G)\).

**Integrated witness obstruction.** Call a retained edge *critical* if deleting it increases independence. Write \(a(q)=\mathbb E\alpha(G_q)\). Differentiating the finite product expectation one edge at a time gives \(-q a'(q)=\mathbb E[\#\text{ retained critical edges}]\): the derivative for one edge is minus its pivotal probability over all the other edges, and its own retention is independent of that event.

For a vertex \(z\), let \(C_z(q)\) count retained critical edges \(uv\) such that \(N_G(u)\cap N_G(v)=\{z\}\), using the **original** graph for the neighborhoods. I obtain regular \(K_4\)-free graphs with
\[
p\int_p^1 \mathbb E C_z(q)\,\frac{dq}{q}\ \longrightarrow\ \infty
\qquad (p=D^{-1/2}).
\]
In particular, this group's integrated charge cannot be bounded by a constant times the size of its independent common neighborhood. The construction is as follows.

1. **A selector.** Take a path on \(2t-1\) vertices and attach a pendant edge at each of its \(t\) odd-position vertices. Use the line graph of this tree, calling the pendant edges *terminals*. The terminals form an independent set. The selector has independence number \(t\): the odd vertices cover every tree edge, and the pendant edges form a matching of size \(t\). Without terminals the maximum is \(t-1\). For *each prescribed terminal* there is a size-\(t\) matching using only that terminal among the terminals: take its pendant edge and perfectly match the two even-length path segments left on either side. The selector is \(K_4\)-free since the tree has maximum degree three and pairwise intersecting tree edges share an endpoint.

2. **A block and a shared neighbor.** Take two selectors and join their terminal sets by all \(t^2\) cross edges. The block has independence number \(2t-1\): at least one side must use no terminals, and the bound is attained. Removing any one cross edge raises it to \(2t\), by the prescribed-terminal matchings at its endpoints. No triangle uses a cross edge. Take \(m=t^2\) disjoint blocks and add one vertex \(z\) adjacent to every terminal. Call this graph \(B\). It is \(K_4\)-free because the neighborhood of \(z\) is a disjoint union of complete bipartite graphs. All \(mt^2\) cross edges now have common neighborhood exactly \(\{z\}\). Including \(z\) gives size at most \(1+m(2t-2)\), so \(\alpha(B)=m(2t-1)\).

3. **Regular completion that preserves witnesses.** Take \(t\) a growing multiple of 16, put \(s=mt=t^3\), and set \(D=2s=\deg_B(z)\), the maximum degree of \(B\). Start with \(2s\) copies of \(B\), in two batches of \(s\). For each vertex label \(x\) of \(B\), split its deficit \(D-\deg_B(x)\) into at most eight positive integers \(k\le s/4\), using no pieces for zero deficit. For each piece introduce a separate complete tripartite filler with parts \(A_0,A_1,A_2\) of size \(s\). Remove \(k\) disjoint perfect matchings between \(A_1,A_2\). Add a \(k\)-regular bipartite graph between \(A_1\) and the first batch of copies of \(x\), and another between \(A_2\) and the second batch. The matchings and regular bipartite graphs exist by cyclic shifts.

   This makes every degree exactly \(D\). No triangle crosses a filler boundary: each filler vertex sees only copies of one label outside, and each outside vertex sees at most one part of that filler. Thus the graph remains \(K_4\)-free, with the specified cross-edge common neighborhoods unchanged. A filler's independence number is \(s\), since a perfect matching remains between \(A_1,A_2\) and \(A_0\) is complete to both. Taking \(A_0\) always realizes that maximum without using an attachment edge.

4. **Survival throughout an interval.** Uniformly for \(1-t^{-2}\le q\le1\), with probability \(1-o(1)\) every thinned filler still has independence number \(s\). Indeed, for any filler vertex and opposite part, the probability of losing at least \(s/16\) additional edges into that part is at most \(2^s t^{-s/8}\). There are \(O(s^2)\) such tests because \(|B|=1+m(6t-4)=O(s)\) and there are at most \(8|B|\) fillers. When no test fails, perfectly match \(A_0\) to \(A_1\), possible by minimum bipartite degree at least \(s/2\). Now match those pairs to \(A_2\), requiring adjacency to both members. On either side of this second matching problem at most \(s/4+2s/16<s/2\) candidates are missing per vertex, counting both original removals and thinning. Hall's theorem again applies. The resulting \(s\) disjoint triangles certify the upper bound, and \(A_0\) still attains it. On this event the global independence number is exactly the sum of the thinned base-copy independence numbers plus \(s\) per filler, irrespective of the attachment edges.

   Fix one block in one base copy. Its \(t^2\) cross edges all survive with probability \(q^{t^2}\ge1/4\). Its internal selector edges and its edges to \(z\) number \(O(t)\), so all of those survive except with probability \(O(1/t)\). When both conditions and the filler certificates hold, **every cross edge of that block is critical**, regardless of thinning in other blocks. Indeed, without \(z\) the block optima add. Including \(z\) costs at least one vertex in this intact block, since neither selector may use terminals, so it cannot improve the total. Deleting a cross edge now increases the optimum attainable without \(z\) by one. The filler certificates make this a gain in the whole graph.

For all sufficiently large \(t\), the joint event in the last paragraph has probability at least \(1/8\) by the union bound. Summing over the \(m\) blocks of **one** base copy gives \(\mathbb E C_z(q)\ge mt^2/8\) on the entire interval. Its length is \(t^{-2}\), so the claimed normalized integral is at least
\[
\frac{pm}{8}=\frac{\sqrt t}{8\sqrt2}.
\]

The obstruction is local, not global. In fact \(\alpha(B)\ge |B|/3\), and each filler supplies its unattached third, so the regular examples themselves have \(\alpha(G)\ge |V(G)|/3\) and easily satisfy the comparison. What fails is budgeting the integrated loss separately by each distinct independent common neighborhood. A global bound that also charges the disjoint selector witnesses is not ruled out; I have no such bound for arbitrary regular \(K_4\)-free graphs.
