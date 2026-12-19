{
  "found": true,
  "label": "Conjecture 1",
  "original_statement": "Conjecture 1. For any graph G\n\\[\\frac{n}{n-\\sqrt{s^{+}}}\\leq\\omega(G).\\]",
  "hypotheses": [
    "Let G be a graph, with no isolated vertices, with n vertices, edge set E with |E| = m, average degree d, chromatic number χ(G) and clique number ω(G).",
    "We also let A denote the adjacency matrix of G and let µ = µ₁ ≥ . . . ≥ µₙ denote the eigenvalues of A.",
    "The inertia of A is the ordered triple (π, ν, γ) where π, ν and γ are the numbers counting muliplicities of positive, negative and zero eigenvalues of A respectively.",
    "Let\n\\[s^{+}=\\sum_{i=1}^{\\pi}\\mu_i^2\\quad\\text{and}\\quad s^{-}=\\sum_{i=n-\\nu+1}^{n}\\mu_i^2.\\]",
    "Note that:\n\\[\\sum_{i=1}^{n}\\mu_i^2=\\operatorname{tr}(A^2)=2m=s^{+}+s^{-}.\\]"
  ],
  "differences": [
    {
      "what": "(A) omits the standing hypothesis “with no isolated vertices”.",
      "matters": false,
      "why": "This changes the stated domain, but no counterexample is lost by deleting isolates. A nonempty edgeless graph satisfies (A) with equality. If G has an edge, deleting all isolates preserves ω and s⁺: it removes only zero eigenvalues. It decreases or leaves unchanged n(1−1/ω), so a violation by G yields a violation by the graph with no isolates, even if G itself is outside the original domain."
    },
    {
      "what": "(A) explicitly says “simple graph”, writes G=(V,E) and n=|V|, and defines the clique number rather than just naming it.",
      "matters": false,
      "why": "These make the original graph and clique-number conventions explicit. Neither statement requires connectedness, regularity, genericity, or a bound on the number of vertices."
    },
    {
      "what": "(A) writes A(G), λᵢ and ω in place of A, µᵢ and ω(G), and sums directly over λᵢ>0 rather than indexing the first π eigenvalues. It omits the auxiliary notation µ=µ₁, d, χ(G), ν, γ and s⁻.",
      "matters": false,
      "why": "Both use the same adjacency matrix and count each positive eigenvalue with multiplicity, without normalization. None of the omitted auxiliary quantities changes the bound."
    },
    {
      "what": "(A) gives the rearranged inequality as (3) and the original fraction with its sides exchanged as (4). In (B) the conjecture has a label but no equation number; (B)'s equation (3) is a different bound.",
      "matters": false,
      "why": "For a simple graph of positive order, s⁺≤2m≤n(n−1)<n² and ω≥1. Thus n−√s⁺ and ω are positive, so the rearrangement is reversible."
    }
  ],
  "corrected_statement": "For every simple graph G on n vertices with no isolated vertices, let ω be its clique number and let s⁺ be the sum of λᵢ² over its positive adjacency eigenvalues, counted with multiplicity. Then \\(\\omega\\geq\\frac{n}{n-\\sqrt{s^{+}}}\\)."
}
