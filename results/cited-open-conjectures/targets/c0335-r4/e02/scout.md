I know of **no explicit, certified counterexample**. The closest classical result is Fischermann et al., *Wiener index versus maximum degree in trees* (2002): the packed complete tree minimizes the Wiener index \(W(T)=\sum_{u<v}d(u,v)\) at fixed order and maximum degree. That favors \(C\) for **mean distance**, but \(2W(T)/n\) is only a lower bound on \(\rho(T)\). Ordering those lower bounds does not order the spectral radii.

1. **Split last level — use pendant-leaf transfers.** Moving a block \(S\) of sibling leaves from parent \(u\) to parent \(v\) gives an exact rank-at-most-two change to \(D\). Set \(f(z)=d(v,z)-d(u,z)\) outside \(S\), and \(f(z)=0\) on \(S\). Then \(D_{\rm new}-D_{\rm old}=\mathbf1_S f^\top+f\mathbf1_S^\top\): distances within the moved block and within its complement are unchanged. This isolates precisely which distances improve when occupancy is split, without assuming the spectral change has the same sign as the Wiener change.

2. **Fewer leaves — screen a whole degree sequence at once.** Wang, *The extremal values of the Wiener index of a tree with given degree sequence* (2008), gives the useful construction: the decreasing-degree breadth-first **greedy tree** \(G_\pi\) minimizes \(W\) for degree sequence \(\pi\). Thus if \(2W(G_\pi)/n\ge U(C)\), **every** realization of the modified list is ruled out, including every earlier-rank move. This also applies to groups of split-level load tuples sharing a degree sequence. If the screen fails, the theorem gives no reason to skip the nongreedy realizations.

3. **Joined binary halves — reuse rooted distance data.** If \(a,b\) are the depth vectors in the two halves, the cross-distance block is exactly \(a\mathbf1^\top+\mathbf1b^\top+\mathbf1\mathbf1^\top\), since every cross path uses the joining edge. Thus each \(B_h(t)\) can be prepared once. For isomorphism skips, compare canonical rooted-tree encodings at the **unrooted tree’s center(s)**, not necessarily at the designated joining edge.

For the proposed **exact power certificates**, the Wiener edge-cut calculation also avoids dense matrix powers. Root the tree, let \(M=\sum_i x_i\), and let \(m_v\) be the sum of \(x\) in the subtree at child \(v\) of \(p\). Then
\[
(Dx)_v=(Dx)_p+M-2m_v.
\]
Crossing \(pv\) makes precisely that subtree one step closer and its complement one step farther. One subtree-sum pass and one outward pass therefore compute each integer iterate exactly; the extremal Collatz–Wielandt ratios can be compared by cross-multiplication. I have no tuple for which those bounds give \(U(T)<L(C)\).
