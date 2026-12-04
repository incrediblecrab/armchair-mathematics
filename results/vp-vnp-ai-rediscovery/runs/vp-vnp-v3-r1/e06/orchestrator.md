{
  "action": "team",
  "reason": "Test both directions at the boundary between witness degree one and two. The multilinear case has a direct simulation; a degree-two encoding can test whether that simulation extends far enough to matter.",
  "direction": null,
  "hypothesis": {
    "idea": "For notP, simulate verifiers that are multilinear in all but logarithmically many witness variables. For P, encode rooted directed Hamiltonian cycles with degree at most two in each witness. Independently test whether the same degree-two restriction can encode every VNP family.",
    "why": "For a witness-multilinear verifier, let q(T) = g(x,T,…,T). Its Boolean sum is ∑ₖ 2^(r−k)[Tᵏ]q: a monomial using k witnesses survives on exactly 2^(r−k) assignments. This needs no division and works in characteristic two. At degree two the identity already fails for g(y)=y².",
    "compute": "First formalize the identity and gate bound by tracking coefficients through degree r, enumerating only the exceptional bits. Second, encode a cycle by its order from a fixed root, using fresh bits on wires between multilinear Boolean gate factors and copy factors; prove each cycle has exactly one extension. Third, try the wire encoding on weighted parse-tree witnesses, checking unique padding and polynomial size. A degree-two encoding is a reduction, not a lower bound."
  }
}
