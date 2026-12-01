{
  "faithful": true,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "Conjecture 5.22. Let w = (w₁, ..., wₙ) ∈ ℕⁿ_{≥1} and g ∈ ℂ[x₁, ..., xₙ] be a w-weighted homogeneous polynomial of w-degree d₀ ≥ 1. Suppose that g defines a hypersurface with an isolated singularity in 𝔸ⁿ_ℂ. Then we have ∑_{1≤i≤n, e∤wᵢ, e∤d₀−wᵢ} (wᵢ/e − ⌊wᵢ/e⌋) ≥ ∑_{1≤i≤n, e∤wᵢ, e∤d₀−wᵢ} (d₀/e + 1 − ⌊d₀/e⌋) wᵢ/d₀ for all positive integers e.",
  "reason": "Conjecture 5.22 says “for all positive integers e,” so e=3 is allowed even though 3>d₀, and its printed factor “d₀/e + 1 − ⌊d₀/e⌋” is exactly 1+{d₀/e}. With positive weights (1,1) of gcd 1, both monomials have weighted degree 2, and ∇g=(2x₁,2x₂) vanishes only at the origin, where g=0. For both indices wᵢ=d₀−wᵢ=1, so I₃={1,2} and the asserted inequality is false: 1/3+1/3=2/3 < (1+2/3)(1/2+1/2)=5/3. I find no prior report of this witness or exclusion of this case in the supplied text.",
  "check_next": "Check for an author correction before attributing the failure to the intended inequality: in the proof of Proposition 5.23, the case “If d_J ∤ υd₀” uses the weaker factor “(υd₀/d_J − ⌊υd₀/d_J⌋)”. With {d₀/e} instead of 1+{d₀/e}, this witness gives equality, 2/3=2/3."
}
