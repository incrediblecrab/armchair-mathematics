> \[
> \dim_K \operatorname{Tor}^{K[\theta]}_r(R_\Delta,K)_N
> =
> \sum_{\substack{S\subseteq[d]\\ \mathrm{wt}\,S=N}}
> \dim_K \widetilde H^{\#S-r-1}(\mathrm{Sd}_S(\Delta);K).
> \tag{14}
> \]

- **Simplicial complex and dimension:** “A (finite, regular) simplicial complex \(\Delta\) on a vertex set \(V=[n]:=\{1,\ldots,n\}\) is a collection of subsets \(F\subseteq V\) called faces such that if \(F\) is a face of \(\Delta\) and \(G\subseteq F\), then \(G\in\Delta\).” “In this article, we allow singletons to be nonfaces in our definition of a simplicial complex.” “A facet, or maximal face, is a face in \(\Delta\) that is not properly contained in any other face of \(\Delta\). The dimension of a face \(F\) is \(\dim F=|F|-1\), and \(\dim\Delta=\max\{\dim F:F\text{ is a facet of }\Delta\}\).”
- **Field and face ring:** “Let \(K\) be a field and let \(S=K[x_1,\ldots,x_n]\) be a polynomial ring.” “If \(\Delta\) is a simplicial complex on \(n\) vertices then define the Stanley-Reisner ideal of \(\Delta\) to be \(I_\Delta=(x_G:G\text{ is a nonface of }\Delta)\), where \(x_G=\prod_{v\in G}x_v\), and the Stanley-Reisner ring to be the quotient \(R_\Delta:=S/I_\Delta\).”
- **Universal parameters:** “For a simplicial complex \(\Delta\) of dimension \(d-1\), the universal system of parameters \(\theta=(\theta_1,\ldots,\theta_d)\) of \(R_\Delta\) are
  \[
  \theta_k=\sum_{\substack{F\in\Delta\\\#F=k}}x_F\in R_\Delta,\quad k=1,\ldots,d.
  \]
  They form a homogeneous system of parameters.”
- **Parameter ring and coloring:** “It says that the shape of the minimal free resolution of \(R_\Delta\) over the parameter ring \(K[\theta]\) is governed by the barycentric subdivision \(\mathrm{Sd}\,\Delta\), colored so that the barycenter of a face \(F\) of a simplicial complex \(\Delta\) of dimension \(d\) has color \(\#F\) in \(\mathrm{Sd}\,\Delta\).”
- **Grading:** “under their grading specialization \(\epsilon_k\mapsto k\), where \(\epsilon_k\) is the \(k\)-th standard basis vector in \(\mathbb N^d\)”
- **Weight and rank selection:** “Here \(d=\dim\Delta+1\), the weight \(\mathrm{wt}\,S:=\sum_{k\in S}k\) records the internal degree, and \(\mathrm{Sd}_S\Delta\) is the rank-selected subcomplex of the barycentric subdivision \(\mathrm{Sd}\,\Delta\), (i.e., the order complex of \(\{F\in\Delta:F\ne\varnothing,\#F\in S\}\)).”
- **(Co)homology:** “All (co)homology is reduced and taken with coefficients in \(K\). Since the complexes involved are finite and \(K\) is a field, \(\widetilde H^i(\delta;K)\) is dual to \(\widetilde H_i(\Delta;K)\) by the universal coefficient theorem, so the two have the same dimension.”
