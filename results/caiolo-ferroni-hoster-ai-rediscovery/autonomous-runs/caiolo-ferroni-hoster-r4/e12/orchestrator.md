{
  "action": "deepen",
  "reason": "Four ordered projective subspaces can have identical pairwise intersection dimensions but different lattices of flats. A single matrix parameter isolates this variation and makes an exhaustive finite search possible.",
  "hypothesis": {
    "idea": "Let D=F₂^m and take all nonzero vectors in the union of D⊕0, 0⊕D, graph(I), and graph(T) inside D⊕D. Start at m=6 by comparing T with rational canonical blocks (p³), (p²,p), and (p,p,p), where p(z)=z²+z+1.",
    "why": "In all three examples the four subspaces are pairwise complementary. But the flat spanned by S⊕S meets graph(T) in dimension dim(S) exactly when S is T-invariant. The three block choices therefore change incidences inside proper flats without changing rank, point count, or pairwise overlap.",
    "compute": "Sweep all binary similarity classes T for m=5,6, including singular T. Reuse the ambient-hyperplane recursion, memoizing ordered quadruples of restricted subspaces up to simultaneous change of basis. Keep nonspanning restrictions during incidence counting; count an ambient subspace as a flat span only when its four restrictions span it. Test each gamma polynomial by exact Sturm count. For any deficit, report the blocks of T, recompute H* by the defining incidence inversion, and certify the deficit directly on its square-free part."
  }
}
