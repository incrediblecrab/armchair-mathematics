{
  "action": "deepen",
  "reason": "Pairwise attainability does not show that maximum sets can be balanced. Testing that balance on tight 16-vertex cores also gives an exact test for 17-vertex obstructions obtained by adding one vertex.",
  "hypothesis": {
    "idea": "A tight core H may admit a balanced distribution, yet every such distribution may hit a legal neighborhood S with probability greater than 5/8. A new vertex adjacent precisely to S would then have inclusion probability below 3/8.",
    "why": "Any feasible distribution on the extension restricts to maximum sets of H with every marginal exactly 3/8, since α(H)=6=3|V(H)|/8. Conversely, the new vertex can be included whenever the sampled set avoids S. Thus the extension is feasible exactly when some balanced distribution avoids S with probability at least 3/8.",
    "compute": "Enumerate connected triangle-free subcubic planar cores H on 16 vertices with α(H)=6. Test the balance equations on their maximum sets. For each feasible core, maximize the probability of avoiding S for every independent subset S of one to three degree-at-most-two vertices, up to symmetry, retaining only planar extensions. If balance fails or an optimum is strictly below 3/8, output the offending graph and nonnegative integer weights w, and verify 8 max_I w(I) < 3w(V) by exhaustive independent-set enumeration."
  }
}
