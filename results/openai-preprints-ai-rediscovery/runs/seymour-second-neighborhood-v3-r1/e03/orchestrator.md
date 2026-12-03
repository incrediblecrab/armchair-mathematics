{
  "action": "synth",
  "reason": "Combine the blow-up equivalence with arc pruning. Minimizing a weighted counterexample makes pruning available in both the graph and its reverse, with the two sets of inequalities coupled by one matrix. This uses a global constraint absent from the Paley obstruction.",
  "direction": "P",
  "hypothesis": {
    "idea": "Minimize (vertex count, arc count) among templates admitting positive weights with Mx > 0, where M is the signed-neighbor matrix. Show N = M⁻¹ exists and is entrywise nonnegative. Then the reverse template is equally minimal: its matrix is Mᵀ and Nᵀ1 gives positive gaps.",
    "why": "For each rational b > 0, the polyhedron x ≥ 0, Mx ≥ b is nonempty by scaling. Every feasible point has full support: restricting to its support can only remove second neighbors, so a proper support would yield a smaller weighted counterexample. At an extreme point all n independent active constraints must therefore come from Mx ≥ b. Thus M is invertible and M⁻¹b ≥ 0 for every rational b > 0.",
    "compute": "For each arc a→u, let L be the exact second neighbors lost from row a when that arc is deleted, and let c be 2 if an alternative two-step path a→u exists, 1 otherwise. Prove c N[u,k] ≥ 𝟙[a=k] + Σ_{w∈L} N[w,k] for every k: if it fails, weights N(e_k+ε1) preserve positive gaps after pruning for small rational ε > 0. Derive the reverse inequalities on Nᵀ as well. Seek a nonnegative sum of the forward and reverse inequalities that cancels the N entries but retains a positive diagonal indicator; start with arcs participating in unique two-step paths, where both loss sets have explicit witnesses."
  }
}
