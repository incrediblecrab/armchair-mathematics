{
  "action": "deepen",
  "reason": "Search beyond pairs of atoms without increasing the exponent. Projecting C₂⊕C₄³ onto C₄³ makes avoidance an exact linear system over F₂: one consistency test decides all binary lifts of a projected sequence.",
  "hypothesis": {
    "idea": "In Q=C₄³, take three copies of each vector of a basis E, three copies of each vector of a second basis F, and four arbitrary additional terms. Test whether any such 22-term sequence lifts to G=C₂⊕Q with no 12-term zero sum.",
    "why": "Here D(G)=11 and k₀=3, so 22 is exactly the required length. This family contains the previously excluded pairs of basis atoms: their long-coordinate generators project to the two tripled bases. The four additional terms and all binary labels are now unrestricted.",
    "compute": "Fix E as the standard basis and enumerate F up to coordinate and column permutations. Starting with the 18-term core, impose Σ_{i∈W}h_i=1 over F₂ for every indexed 12-subset W summing to zero in Q. Prune inconsistent cores immediately: their contradiction persists under every extension. Otherwise append the four Q-terms in nondecreasing order, adding only equations involving the new index. At a consistent length-22 leaf, output the explicit lift (h_i,q_i) and independently compute its exact N₁₂ by subset DP. If no leaf survives, report only the family exclusion."
  }
}
