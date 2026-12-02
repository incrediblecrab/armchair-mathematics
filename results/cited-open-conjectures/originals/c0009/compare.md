{
  "found": true,
  "label": "Conjecture 4.13",
  "original_statement": "Conjecture 4.13. For any a ⩾ 3 and b ⩾ 2, we have Rord (Camon , Pbalt ) = ⌈(a − 12 )(b − 1)⌉.",
  "hypotheses": [
    "In this paper, we consider all graphs to be undirected, simple and finite, and we assume each graph to have a vertex set of the form {0, 1, 2, . . . , n − 1} for some n ∈ N. Moreover, we use |G| to denote the order, i.e., the number of vertices, of a graph G, and Kn to denote the complete graph of order n. We consider two graphs G1 and G2 to be equal, and denote this by G1 = G2 , if they have the same vertex set and the same edge set.",
    "For any graphs H1 , H2 , . . . , Hk with k ∈ N, the ordered Ramsey number Rord (H1 , H2 , . . . , Hk ) is defined as the smallest n ∈ N for which every k-edge-coloring of Kn contains Hj as a monochromatic subgraph of color j for some j ∈ {1, 2, . . . , k}, with the vertices appearing in the same order as in Hj . The definition is essentially the same as that of the Ramsey number R(H1 , H2 , . . . , Hk ), with the difference that the embedding φ : V (Hj ) → V (Kn ) is additionally required to be increasing.",
    "The ordered Ramsey number Rord (H1 , H2 , . . . , Hk ) is the permutational Ramsey number R(H1Γ1 , H2Γ2 , . . . , HkΓk ), where all the groups Γ1 , Γ2 , . . . , Γk are trivial and contain only the identity permutation.",
    "For each n ∈ N, let Pnmon denote the monotone path graph of order n, i.e., the graph of order n in which two vertices are adjacent if and only if they are consecutive integers.",
    "Now, for any n ⩾ 3, let Cnmon denote the monotone cycle graph of order n, which arises from Pnmon by adding the edge {0, n − 1}. Also, for convenience, let C2mon := K2 .",
    "We define the alternating path graph of order n ∈ N, denoted by Pnalt , as the path graph of order n with the underlying path (0, n − 1, 1, n − 2, 2, n − 3, . . . , ⌊ n2 ⌋); see Figure 1.",
    "In the remainder of the section, we present the computational results obtained via Kissat. While doing so, we assume that both argument graphs have at least three vertices, since otherwise it is trivial to obtain the desired ordered or cyclic Ramsey number."
  ],
  "differences": [
    {
      "what": "(A) uses the reflective Ramsey number; (B) uses the ordered Ramsey number.",
      "matters": true,
      "why": "(B) counts only increasing embeddings. (A) also counts decreasing embeddings. Reflection preserves the monotone cycle but changes the labeled alternating path for every path order at least 3. Thus R_ref ≤ R_ord: a reflective value below (A)'s prediction need not refute (B). A reflective value above (B)'s ceiling would refute both."
    },
    {
      "what": "(A) takes the floor; (B) takes the ceiling. The flattened ‘12’ in the supplied quotation represents ½.",
      "matters": true,
      "why": "In (A)'s notation the unrounded product is (a−1)(b−½) in both statements. For odd path order a it is an integer. For even a the ceiling is one larger than the floor, so a value equal to the ceiling can violate the floor prediction without violating the original. For example, at path order 4 and cycle order 3, (A) predicts 7, while (B)'s Table 9 gives the ordered value 8."
    },
    {
      "what": "(A) puts the path first and calls its order a; (B) puts the cycle first and calls its order a.",
      "matters": false,
      "why": "Swapping the two edge colors interchanges the two arguments. Once a and b are renamed with their graphs, the argument order creates no discrepancy."
    },
    {
      "what": "(A) requires path order at least 3; (B) explicitly includes path order 2. Both require cycle order at least 3.",
      "matters": false,
      "why": "Every parameter pair in (A) is in the original range after renaming. The three-vertex cutoff in (B) concerns the computations, not the conjecture. The omitted path is K₂, for which the original ordered number equals the cycle order."
    },
    {
      "what": "(B) defines the order-two monotone cycle as K₂; (A) gives no order-two cycle convention.",
      "matters": false,
      "why": "Neither statement uses a cycle of order 2."
    },
    {
      "what": "The label is 4.7 in (A) and 4.13 in (B).",
      "matters": false,
      "why": "Renumbering does not change a claim. Conjecture 4.7 in (B) concerns cyclic Ramsey numbers of two monotone paths."
    }
  ],
  "corrected_statement": "For integers a ≥ 2 and b ≥ 3, \\(R_{\\mathrm{ord}}(P_a^{\\mathrm{alt}},C_b^{\\mathrm{mon}})=\\lceil(a-1)(b-\\tfrac12)\\rceil\\), with the trivial permutation group on each argument."
}
