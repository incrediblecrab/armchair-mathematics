{
  "action": "deepen",
  "direction": "notP",
  "reason": "Search for a (4,17) witness whose output depends only on a binary linear syndrome. Unlike a local cube relaxation, a feasible solution specifies the function on every input. The verified amplification reduction then turns 17 > 4² into notP.",
  "hypothesis": {
    "idea": "Represent f(x) = g(⊕ᵢ xᵢvᵢ) with labels vᵢ in F₂ᵈ and g(0)=0. A minimal sensitive row has linearly independent labels: deleting a nonempty zero-sum subset would preserve its accepting syndrome. Thus a row is represented by a set R of at most four labels, and different rows may reuse the same label on distinct coordinates.",
    "why": "For a fixed coloring g, packing and sensitivity become integer linear constraints on row multiplicities. Only 32 syndrome inputs need sensitivity checks at d=5, the first rank not excluded by the binary-degree bound. No permutation symmetry between the 17 rows is required.",
    "compute": "Start at d=5. Search jointly for g and nonnegative integer counts a_R of minimal accepting row types, with ∑ᴿ a_R=17. At every syndrome z impose ∑ᴿ a_R · #{v∈R : g(z+v)≠g(z)} ≤ 4. Break change-of-basis symmetry by fixing one longest used row to standard basis vectors. Replay any model in Lean using distinct coordinates for every row copy. If rank five is excluded, retain the exclusion as rank-specific and move to d=6."
  }
}
