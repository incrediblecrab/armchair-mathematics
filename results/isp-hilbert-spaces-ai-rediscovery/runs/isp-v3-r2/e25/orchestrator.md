{
  "action": "team",
  "direction": null,
  "reason": "Neither Lean theorem is proved. After two rounds testing the ternary model, pursue the general positive direction and test the model in both directions.",
  "hypothesis": {
    "idea": "Test three conditions weaker than those that failed earlier: small essential norm instead of norm compactness, bounded orbit vectors instead of bounded decoders, and a closable root instead of a bounded root.",
    "why": "Each has a decisive implication. A nonzero localized limit can supply an orbit annihilator; bounded vectors matching every finite head put the cyclic vector 1 in the closed orbit; a closable tail root gives a proper invariant graph.",
    "compute": "1. For general T, take bounded finite-moment annihilating pairs with nonzero weak limits x,y. Bound |⟨y,p(T)x⟩| by the essential norm of p(T) times the two tail-norm limsups. Seek p_j with essential norms tending to zero but p_j(T)x tending weakly to nonzero z; applying the bound to q p_j then annihilates every q(T)z. 2. For W and each nonzero x, let c_m be the infimum of ‖p(W)x‖ subject to E_m p(W)x=1, where E_m is conditional expectation onto the first m digits. Use the exact head recursion to seek sup_m c_m<∞ for fixed x, without bounding polynomial coefficients. Weak compactness would give 1∈K_W(x). 3. On three algebraically independent polynomial orbits of the tail W₁ with dense joint span, define a module map R by u₀↦u₁↦u₂↦−λ₀²W₁u₀. Test closability via its adjoint domain. If closable, the closure of {(-R²v/λ₀²,-Rv/λ₀,v)} is W-invariant by the cube identity and proper by closability."
  }
}
