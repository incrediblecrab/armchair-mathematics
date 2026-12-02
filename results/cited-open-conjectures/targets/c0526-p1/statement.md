> Part (c) asks that the \(\gamma\)-vector of \(h_{\widetilde D}=Z_{\widetilde D}/t\), that is, the vector of coefficients \(\gamma_{\widetilde D,j}\) in the expansion (3.8) recorded in Section 3, satisfy the Frankl–Füredi–Kalai inequalities; equivalently, that it be the \(f\)-vector of a balanced simplicial complex.

1. **Fence and order polynomial (§1):** “The fence on \(\widetilde D\) elements is the poset \(x_1<x_2>x_3<x_4>\cdots\), and an order-preserving map from it to the chain \(1<2<\cdots<M\) is the same thing as a word whose letters alternately weakly rise and weakly fall. For integers \(\widetilde D\ge1\) and \(M\ge1\), let \(\Omega_{\widetilde D}(M)\) count these weakly alternating words
   \[
   (y_1,\ldots,y_{\widetilde D})\in\{1,\ldots,M\}^{\widetilde D},\qquad y_1\le y_2\ge y_3\le y_4\ge\cdots.
   \]”

2. **Normalized numerator and zigzag Eulerian convention (§1):** “The generating functions of these order polynomials define the normalized numerators \(h_{\widetilde D}\) by
   \[
   \sum_{M\ge1}\Omega_{\widetilde D}(M)t^{M-1}
   =\frac{h_{\widetilde D}(t)}{(1-t)^{\widetilde D+1}},\qquad
   Z_{\widetilde D}(t)=th_{\widetilde D}(t). \tag{1.1}
   \]
   The convention \(Z_{\widetilde D}=th_{\widetilde D}\) is the one used to compare with the zigzag Eulerian polynomials of Petersen and Zhuang [20, Eq. (1), Lemma 2.2].”

3. **Degree and reciprocity (§1):** “In particular, \(h_1=h_2=1\), and \(h_{\widetilde D}\) is a monic reciprocal polynomial of degree \(\widetilde D-2\) for \(\widetilde D\ge2\).”

4. **\(\gamma\)-expansion (§3.3):** “Its exponent \(p-r-1\) becomes \(\widetilde D-2\), so for \(\widetilde D\ge2\) the conclusion is
   \[
   h_{\widetilde D}(t)=
   \sum_{j=0}^{\lfloor(\widetilde D-2)/2\rfloor}
   \gamma_{\widetilde D,j}\,t^j(1+t)^{\widetilde D-2-2j},
   \qquad \gamma_{\widetilde D,j}\ge0. \tag{3.8}
   \]”
