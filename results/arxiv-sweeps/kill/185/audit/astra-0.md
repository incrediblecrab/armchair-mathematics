{
  "faithful": true,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "Conjecture 5.22. Let w = (w₁, ..., wₙ) ∈ ℕⁿ_{≥1} and g ∈ ℂ[x₁, ..., xₙ] be a w-weighted homogeneous polynomial of w-degree d₀ ≥ 1. Suppose that g defines a hypersurface with an isolated singularity in 𝔸ⁿ_ℂ. Then we have\n∑_{1≤i≤n,e∤wᵢ,e∤d₀−wᵢ} (wᵢ/e − ⌊wᵢ/e⌋) ≥ ∑_{1≤i≤n,e∤wᵢ,e∤d₀−wᵢ} (d₀/e + 1 − ⌊d₀/e⌋) wᵢ/d₀\nfor all positive integers e.",
  "reason": "Conjecture 5.22 says “for all positive integers e”, so e=3 is allowed even though 3>d₀, and its printed factor “d₀/e + 1 − ⌊d₀/e⌋” is exactly 1+{d₀/e}. With n=2 and positive coprime weights (1,1), both monomials of g=x₁²+x₂² have weighted degree 2, and ∇g=(2x₁,2x₂) vanishes only at the origin, which lies on g=0. For both indices, wᵢ=d₀−wᵢ=1 is not divisible by 3, so I₃={1,2}. The left side is 1/3+1/3=2/3, strictly less than the right side (1+2/3)(1/2+1/2)=5/3. No witness or exclusion is recorded in the supplied text; §1.2 says the authors “predict that every d ∈ D_w satisfies this condition”.",
  "check_next": "Check for an author correction before extending the verdict beyond the printed conjecture: in the proof of Proposition 5.23, the display following “If d_J ∤ υd₀” uses the weaker factor “υd₀/d_J − ⌊υd₀/d_J⌋”. With that fractional-part factor instead of 1+{d₀/e}, this witness gives equality, 2/3=2/3."
}
