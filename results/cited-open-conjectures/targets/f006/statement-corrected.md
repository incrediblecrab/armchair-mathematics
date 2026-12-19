> Question 9.4. Let ∆ be a normal subflag complex of dimension d − 1 on n vertices, that is, the (d − 1)-skeleton of a flag complex. Is diam(∆) ≤ n − d, or at least bounded by a polynomial in n?

- “Throughout, ∆ is a (finite) pure simplicial complex of dimension d − 1 on a vertex set V with |V| = n.”
- “The dual graph G(∆) has the facets of ∆ as nodes, and its edges join facets that are adjacent, i.e. that share exactly d − 1 vertices; diam(∆) is its diameter.”
- “The question is typically asked for normal complexes, i.e. complexes ∆ where for every face σ, including the empty one, the facets containing σ induce a connected subgraph of G(∆).”
- “At the opposite extreme, G₀ requires every clique with at most d vertices to be a face; the complexes with this property are precisely the subflag complexes recently introduced by Benedetti–Pavelka [BP26].”
- “skelₛ consists of the faces with at most s + 1 vertices.”
- “flag (i.e. if every minimal nonface has two elements)”
- “A minimal nonface is a set M ⊆ V with M ∉ ∆ but all proper subsets in ∆; V is always the vertex set of ∆, so minimal nonfaces have at least two elements.”


Added by a person after reading the original (drafted on December 3, 2026 for the follow-up review, and checked against the rendered pages). The question has two alternatives. Only the first, "Is diam(∆) ≤ n − d", can be refuted by one complex; the second ("or at least bounded by a polynomial in n") names no polynomial. This target is the first alternative: every normal subflag complex of dimension d − 1 on n vertices has diam(∆) ≤ n − d. Subflag means that every clique of the 1-skeleton with at most d vertices is a face (the paper’s condition G₀, page 2), equivalently that ∆ is the (d − 1)-skeleton of the flag complex of its graph. For flag normal complexes the bound is a theorem of Adiprasito and Benedetti [AB14]. A verified result of ours gives a normal 2-dimensional complex on 7 vertices with diameter 5 > n − d = 4, but it is not subflag (013 is a 3-clique of its graph and not a face), so it does not answer this question. A counterexample is an explicit list of d-element facets on n vertices forming a pure complex that is normal, contains every clique of at most d vertices of its 1-skeleton as a face, and has two facets at dual-graph distance greater than n − d.
