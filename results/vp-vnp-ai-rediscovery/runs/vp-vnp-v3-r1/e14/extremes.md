{
  "reduction": "Neither Lean target is proved. Let W_K(m) be the largest minimum output circuit size among Boolean sums with verifier arity, degree and gate count at most m. Failure means that one field K and one exponent a satisfy W_K(m) ≤ (m+2)^a at every budget. Using the reported collapse-ascent result, the field search reduces to the algebraic closures of ℚ and of the prime fields: ascend to an algebraic closure, then transfer each fixed-budget test by completeness of algebraically closed fields of the same characteristic. A collapse over 𝔽₂ itself would suffice, but testing only characteristic two cannot prove P.",
  "extreme_profiles": "The dividing line is whether limsup log(1+W_K(m))/log(m+2) is infinite for every candidate field. Growth Θ(m log m) still gives collapse; arbitrarily sparse spikes with unbounded exponents suffice for separation. Over 𝔽₂ there is a narrower hard regime. For a nonzero sum S, let r be witness arity, d verifier degree, v the number of visible variables occurring in S, and D=d−r. Every surviving monomial uses all r witnesses, so deg S ≤ D. The connected output tape needs at least r+v leaves and at least r+v−1 binary gates. Thus 2(r+v)−1 ≤ m, and enumeration versus dense monomial construction gives size(S) = O(min((m+1)2^r, binom(v+D,v))). Along a subsequence with unbounded exponents, both r/log(m+2) and log(binom(v+D,v))/log(m+2) must tend to infinity after passing to a further subsequence.",
  "families": [
    {
      "idea": "Compute the surviving characteristics for a growing budget window.",
      "why": "This distinguishes a single collapsing field from a different field passing each isolated test.",
      "compute": "Fix a and intersect the tests W_K(m) ≤ (m+2)^a for 1 ≤ m ≤ M. Enumerate gate wirings, quantify verifier scalars universally and output scalars existentially, and compare formal coefficients. Quantifier elimination over algebraically closed fields gives the exact characteristic set. As M grows these sets are nested; once characteristic zero drops out, only finitely many primes remain.",
      "progress_signal": "For fixed a, nonempty windows at every M imply one characteristic survives forever: either zero survives, or the remaining nested finite sets have a common prime. An empty window for a=2 is a concrete next milestone; P needs one for every a."
    },
    {
      "idea": "Over 𝔽₂, cut repeated circuit wires rather than branching on all shared witness bits.",
      "why": "This targets verifiers near the leaf bound even when a repeated wire carries information about every witness.",
      "compute": "Merge equal witness leaves and scale visible inputs by t modulo t^(D+1). Let B be the least power of two greater than D. At each Boolean assignment every gate value z has constant term in 𝔽₂, hence z^(2B)=z^B. A wire therefore needs only moment indices 0 through 2B−1. Propagate demanded powers backward: products copy the index, additions use the binomial expansion, and fanout adds indices modulo the power relation. At a witness leaf the summed weight is 0 for index zero and 1 otherwise. Split fanout into binary copies, cut k non-tree wires, enumerate their (2B)^k indices, and contract the remaining tree. Summing the retained t-coefficients recovers S.",
      "progress_signal": "The Lean milestone is a poly(m)(2B)^k circuit bound with no intermediate-degree assumption. For a connected merged tape with N gates and L leaves, k=N−2L+1 ≤ m−2(r+v)+1. This would exclude bounded gate surplus as a source of hardness, independently of retained-bit width."
    },
    {
      "idea": "Compress a pure-witness subcircuit by the parity of its fibers.",
      "why": "A large witness interface need not transmit many contributions to the visible polynomial.",
      "compute": "For a verifier C(x,h(y)) over 𝔽₂, let μ(b) be the parity of the fiber h⁻¹(b). Then S is exactly the sum of C(x,b) over b with μ(b)=1. Compute μ(b) as the full squarefree coefficient of ∏ᵢ(1+hᵢ(y)+bᵢ) after reducing yⱼ²=yⱼ. In particular every fiber is even if the sum of the Boolean degrees of the hᵢ is less than r, regardless of the degree of C.",
      "progress_signal": "Polynomially many odd fibers give a polynomial output circuit; the fiber counts need not be efficiently computable because VP is nonuniform. A collapse proof by this route needs such a cut or sum-preserving rewrite for every verifier, not just for symmetric examples."
    }
  ]
}
