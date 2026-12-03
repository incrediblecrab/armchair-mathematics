REPORT:
**No counterexample exists in the specified sheet-symmetric planted family at \(k=4,n=16\).** The heavy-forest and degree screens left 42 configurations. In each, the degree budget and connectivity force the four arcs from \(P=\{v:d^+(v)=4\}\) to \(Q=\{v:d^-(v)=4\}\) to form a matching.

For all **4,344** compatible forest–matching choices, I added every permitted ordinary arc and tested the resulting maximal host. In 3,048 hosts, deleting one vertex destroyed strong connectivity; in the other 1,296, the first failing deletion had size three. Each failure leaves a nonempty shore with no arc to its nonempty complement among the surviving vertices. The same cut persists in every completion contained in that host. Thus no adjacency reached the stage of needing joint witnesses for its remaining heavy arcs.

An independent count gave a short final obstruction: the last three degree assignments each require two heavy-tree components and ten vertices in \(P\). The component bound permits at most five \(P\)-vertices per component, so each must contain exactly five. But all ten occur in sheet pairs, and the component containing the fixed vertex \(c\) is invariant under sheet swap. It must contain an **even** number of \(P\)-vertices.

This rules out the planted hypothesis, not all order-16 digraphs. It is consistent with the \((4,4)\)-vertex conclusion but does not prove it in general.
