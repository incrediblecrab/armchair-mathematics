REPORT:
**No such inventories exist, for any \(m\).** The exact coefficient matrix for all 115 rooted order-8 types, including the equal-size constraint, has rank 29 over \(\mathbb Q\). Appending the target raises its rank to 30. Thus the proposed degree-seven discrepancy is impossible even with rational multiplicities.

A short certificate explains the obstruction. Set every formal \(p_j=u\), write the resulting branch polynomial as \(F_U(t;u)\), and let \(g_U=\left.\partial_u\log F_U(t;u)\right|_{u=1}\). Direct edge-subset enumeration gave \([t^7](1+t)g_U=0\) for **all 115 types**. In fact,
\[
(1+t)g_U=L_Ut+H_Ut^2,
\]
where \(L_U\) counts vertices with no children and \(H_U\) counts vertices whose descendant subtree has order two. To see why, split the defining sum according to whether \(W\) is empty. For a branch of order \(s\), this gives \(F_U=\prod_V F_V+t^s u(u-1)^{s-1}\), with the product over child branches. For \(s\ge3\), the added term and its \(u\)-derivative both vanish at \(u=1\), so \(g_U=\sum_V g_V\). The order-one and order-two cases give the displayed formula.

On the proposed target, \(K\) becomes \(u^3-u^5\). The same certificate therefore gives \([t^7](1+t)\left.\partial_u(c\,t^7K)\right|_{u=1}=-2c\), forcing \(c=0\). This rules out the hypothesis throughout \(3\le m\le12\) and beyond. No pair reaches the full-numerator test; Conjecture 2.11 itself remains unresolved.
