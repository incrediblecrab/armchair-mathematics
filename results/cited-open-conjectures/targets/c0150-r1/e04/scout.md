I know of **no explicit pair of nonisomorphic trees with equal stable principal specializations**. Three literature leads fit the proposed searches. The closest match is hypothesis 2: its table is exactly a trivariate Ising polynomial, not just an analogue of one.

1. **Leaf extensions: use rooted power-sum evaluation, but compare across parents.** Stanley’s edge-subset expansion and Heil–Ji’s rooted algorithm for comparing tree chromatic symmetric functions give a way to reuse work across attachment sites. Let \(B_{H,v}(q^c)\) be the contribution with root \(v\) fixed to color \(c\), and write \(S_H=\operatorname{ps}(X_H)\). If the branches at \(v\) are \((H_i,v_i)\), then
   \[
   B_{H,v}(z)=z\prod_i\bigl(S_{H_i}-B_{H_i,v_i}(z)\bigr).
   \]
   Computing one such polynomial for each direction of each edge supplies every attachment site without rebuilding the parent. Wright–Richmond–Odlyzko–McKay’s free-tree generator also gives an independent way to enumerate order 20 directly. **Heil–Ji’s separations for the full CSF do not exclude stable collisions**: for that conclusion the power sums must be evaluated at \(p_j=(1-q^j)^{-1}\).

2. **Uniform subdivisions: look for trivariate, not bivariate, Ising twins.** In the notation of Kotek’s *Complexity of Ising polynomials*, up to variable names, the relevant invariant is
   \[
   I_H(x,y,z)=\sum_{A\subseteq V(H)}x^{|A|}y^{e(A)}z^{e(V\setminus A)}.
   \]
   The bivariate Ising work of Andrén–Markström is a source of candidate pairs, but setting \(y=z\) loses the split between the two induced edge counts. I do not recall a specific pair of trees I can confidently say has equal **trivariate** polynomials. An exact alternative to the subset scan is to keep polynomials \(P_v,Q_v\) conditioned on \(v\in A\) or \(v\notin A\). Over children \(u\),
   \[
   P_v=x\prod_u(yP_u+Q_u),\qquad Q_v=\prod_u(P_u+zQ_u).
   \]
   Compare \(P_r+Q_r\) before subdividing. Equality certifies the proposed two-core-color sector for every path length, but says nothing by itself about three core colors.

3. **De Bruijn chains: a forced run depends only on its letter counts, not their order.** This connects the search to the composition-coarsening polynomials of Billera–Thomas–van Willigenburg. Let \(B_0,B_1\) be the root-fixed polynomials of the two rooted paths. A forced run containing \(a\) zero blocks and \(b\) one blocks has weight \(W_{a,b}=L(B_0^aB_1^b)\): all its roots share one color, and the block factors commute. Thus for a word of \(m\) blocks the **entire** marked specialization is
   \[
   \sum_{\pi}(-y)^{m-|\pi|}
       \prod_{J\in\pi}W_{\#0(J),\,\#1(J)},
   \]
   where \(\pi\) ranges over partitions of the word into consecutive intervals. Encoding the letters as parts \(1\) and \(m+1\) makes each interval sum identify its two counts uniquely, so ordinary composition coarsening applies literally. Precompute the \(W_{a,b}\) once per evaluation point and sum by the last interval of each prefix. This tests both \([y^k]\) and \(y=1\) without enumerating joining-edge subsets or assuming that unequal layers cannot cancel.

A tie from any of these filters is only a candidate. For an exact certificate, Stanley’s expansion gives \(D_n S_T=\sum_{F\subseteq E(T)}(-1)^{|F|}D_n/\prod_C(1-q^{|C|})\), with \(C\) ranging over components of \((V,F)\). Comparing these integer polynomials for two explicitly nonisomorphic trees would settle the question negatively; none of the literature leads above supplies that equality.
