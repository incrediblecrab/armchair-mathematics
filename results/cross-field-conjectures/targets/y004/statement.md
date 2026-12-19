> It has been conjectured by Dobbertin [8] that
>
> \[
> NLB_{2n}=2^{2n-1}-2^n+NLB_n,
> \]
>
> which is still unsettled for \(n\geq 4\) [17].

- “Let \(NLB_n\) be the maximum nonlinearity of \(n\)-variable balanced Boolean functions.”
- “Let \(\mathbb F_2\) denote the binary finite field, and let \(\mathbb F_2^n\) be the \(n\)-dimensional vector space over \(\mathbb F_2\). A Boolean function of \(n\) variables is a map from \(\mathbb F_2^n\) to \(\mathbb F_2\). We denote by \(B_n\) the set of all \(n\)-variable Boolean functions.”
- “Let \(f\in B_n\) and \(\operatorname{supp}(f)=\{x\in\mathbb F_2^n:f(x)=1\}\). The cardinality \(|\operatorname{supp}(f)|\) is called the Hamming weight of \(f\), and will be denoted by \(\operatorname{wt}(f)\). The function \(f\) is balanced if \(\operatorname{wt}(f)=2^{n-1}\).”
- “Every Boolean function has a unique algebraic normal form (ANF), which is its multivariate polynomial representation over \(\mathbb F_2\): \(f(x_1,\ldots,x_n)=\oplus_{S\subseteq\{1,2,\ldots,n\}}a_S\prod_{i\in S}x_i\). The algebraic degree of \(f\), denoted by \(\deg(f)\), equals \(\max\{|S|:a_S\neq 0\}\). The function \(f\) is affine, if \(\deg(f)\leq 1\). We use \(A_n\) to denote the set of all \(n\)-variable affine functions. That is, \(A_n=\{g\in B_n:\deg(g)\leq 1\}\).”
- “Let \(f,g\in B_n\). The Hamming distance between \(f\) and \(g\) is \(d(f,g)=\operatorname{wt}(f\oplus g)\). The nonlinearity of \(f\), denoted by \(\operatorname{nl}(f)\), is the minimum distance between \(f\) and the set of affine functions. That is, \(\operatorname{nl}(f)=\min_{g\in A_n}d(f,g)\).”
