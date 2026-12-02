> **Problem 4.9.** Is it true that \([e_{(3,2^{(n-3)/2})}]X_T < 0\) for any CPET tree with \(\Delta = 4\) and having an odd number \(n\) of vertices?

> **Problem 4.6.** Let \(T\) be a CPET tree with \(\Delta(T) = 4\). Is it true that there exists a vertex \(v\) in \(T\) with degree 4 is adjacent to at least two leaves?

- **CPET:** “In this section we proceed to give more explicit formulas for trees with \(\Delta = 4\) and having a connected partition of every type, which we will call CPET in the remaining part of this article.”
- **\(\Delta(T)\):** “the maximum degree \(\Delta(T)\) of \(T\)”
- **Connected partition and type:** “Recall that given a graph \(G\), a set partition \(\{B_1,B_2,\ldots,B_k\}\) of its vertex set \(V(G)\) is called a connected partition of \(G\) if for any \(1\le i\le k\) the subgraph of \(G\) induced by the vertices in \(B_i\) is connected. The type of a connected partition \(\{B_1,B_2,\ldots,B_k\}\) is defined as the integer partition (for detailed definition see Section 2) formed by the cardinalities \(|B_1|,|B_2|,\ldots,|B_k|\).”
- **Integer partition:** “An integer partition of \(n\) is a sequence \(\lambda=(\lambda_1,\ldots,\lambda_\ell)\) of positive integers such that \(\lambda_1+\lambda_2+\cdots+\lambda_\ell=n\).”
- **Repeated parts:** “where \(n\) is the number of vertices of the tree and by convention \(2^k\) means there are \(k\) parts equal to 2.”
- **Chromatic symmetric function:** “Given a graph \(G\) with \(V(G)=\{v_1,\ldots,v_d\}\), the chromatic symmetric function of \(G\) is defined as \(X_G=\sum_\kappa x_{\kappa(v_1)}\cdots x_{\kappa(v_d)}\), where \(\kappa:V(G)\to\{1,2,\ldots\}\) ranges over all proper colorings of \(G\), i.e., \(\kappa(u)\ne\kappa(v)\) for any edge \(uv\in E(G)\).”
- **Elementary symmetric function:** “For \(\lambda=(\lambda_1,\ldots,\lambda_\ell)\), the elementary symmetric function \(e_\lambda\) is defined as \(e_\lambda=e_{\lambda_1}e_{\lambda_2}\cdots e_{\lambda_\ell}\), where for any \(k\ge1\) \(e_k=\sum_{1\le j_1<j_2<\cdots<j_k}x_{j_1}x_{j_2}\cdots x_{j_k}\).”
- **Coefficient notation:** “For any tree \(T\) the coefficient of \(e_\lambda\) in \(X_T\) is given by \([e_\lambda]X_T=\sum_{\mu\dashv\lambda}(-1)^{\ell(\lambda)-\ell(\mu)}b_\mu w(B_{\lambda,\mu})\).”
