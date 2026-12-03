> Question 9.3. Do normal complexes with fd(∆) = 1 satisfy the Hirsch bound? By Main Theorem B and Proposition 8.3, the maximum of diam(∆) over normal 3-dimensional complexes with fd = 1 on n vertices lies between n − 7 (for n ≥ 14) and 2(n − 4).

- **Dimension and vertex count:** “Throughout, ∆ is a (finite) pure simplicial complex of dimension d − 1 on a vertex set V with |V| = n.”
- **Dual graph and diameter:** “The dual graph G(∆) has the facets of ∆ as nodes, and its edges join facets that are adjacent, i.e. that share exactly d − 1 vertices; diam(∆) is its diameter.”
- **Hirsch bound:** “the Hirsch bound diam(∆) ≤ n − d.”
- **Normality:** “The question is typically asked for normal complexes, i.e. complexes ∆ where for every face σ, including the empty one, the facets containing σ induce a connected subgraph of G(∆).”
- **Link:** “The link of a face σ is $\operatorname{lk}_{\Delta}(\sigma)=\{\tau:\tau\cap\sigma=\varnothing,\ \tau\cup\sigma\in\Delta\}$.”
- **Minimal nonface and flagness:** “A minimal nonface is a set M ⊆ V with M ∉ ∆ but all proper subsets in ∆; V is always the vertex set of ∆, so minimal nonfaces have at least two elements.” “flag (i.e. if every minimal nonface has two elements)”
- **Local flagness:** “Let us call ∆ k-locally flag if $\operatorname{lk}_{\Delta}(\sigma)$ is flag for every face σ with |σ| ≥ k. Thus 0-locally flag means flag, and 1-locally flag (or simply “locally flag”) means that all vertex links are flag.”
- **Flag deficiency:** “The flag deficiency of ∆ is $\operatorname{fd}(\Delta):=\min\{k:\Delta\text{ is }k\text{-locally flag}\}=1+\max\{|\sigma|:\sigma\in\Delta,\ \operatorname{lk}_{\Delta}(\sigma)\text{ is not flag}\}$, where by convention max ∅ := −1. Hence fd(∆) = 0 if and only if ∆ is flag, and fd(∆) ≤ 1 if and only if ∆ is locally flag.”
