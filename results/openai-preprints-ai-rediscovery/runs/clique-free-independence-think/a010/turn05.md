REPORT: Neither `answer_P` nor `answer_notP` was proved. Two `sorry`-free Lean lemmas compiled. Write \(B_y=I\cap N(y)\) for the blockers of \(y\) in a maximum independent set \(I\).

`reserved_induced_blocker_matching` proves that if \(S\) is independent and disjoint from \(I\), and \(|B_y\setminus R|\le K\) for every \(y\in S\), then there is an induced matching \(M\) from \(S\) into \(I\setminus R\) with \(|S|\le 2|R|+4K|M|\).

`private_leaf_book_kernel` proves more for \(K_4\)-free graphs of maximum degree \(D\). After removing \(I\) and at most \(|I|D/(K+1)\) other vertices, every remaining edge \(uv\) has the following property. Its remaining common neighbors \(S\) contain \(A\) with \(|S|\le (2+|A|)K\). Each \(a\in A\) has a blocker adjacent to no other vertex of \(A\cup\{u,v\}\). Moreover, every blocker of \(S\) outside \(B_u\cup B_v\) blocks some member of \(A\).

**Informal consequence:** In a hypothetical regular \(K_4\)-free counterexample sequence, put \(k=|I|D/n=o(\log D)\) and \(K=\lceil\sqrt{k\log D}\rceil\). Trimming costs \(o(n)\) vertices. Applying the record’s clique-rich peeling within the retained set gives almost every root \(D^{1-o(1)}\) incident edges with \(D^{1-o(1)}\) private page–blocker pairs each: the sum of the incident edges’ page counts is twice the root’s triangle count, and each summand is at most \(D\).

The gap is that privacy holds **within one book**, not across books. The next target is to bound blocker reuse across spines through one root while controlling edges between their selected pages. Without both controls, these large local matchings give no independent exchange that improves \(I\).
