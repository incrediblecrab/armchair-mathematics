Verifier confirmed a counterexample.

CONSTRUCTION:
Take 𝔤=sp₈(ℂ) of type C₄, with simple roots e₁−e₂, e₂−e₃, e₃−e₄, 2e₄. In e-coordinates use tensor factors λ=(5,5,5,5), ν=(11,10,8,6) and target μ=(15,10,10,10). Their fundamental-weight labels are respectively (0,0,0,5), (1,2,2,6), and (5,0,0,10), so all are dominant integral.

VERIFIER:
VERDICT:
{
  "refutes": true,
  "reason": "For the stated C₄ weights λ=(5,5,5,5), ν=(11,10,8,6), μ=(15,10,10,10), the odd constituent is (t−1)(t+1)(t+3)/48. Its linear coefficient is −1/48.",
  "certificate": "In §4’s Steinberg formula, ρ=(4,3,2,1). Without sign flips the partition argument has coordinate sum 10t; any flip subtracts at least 2(5t+1), making the count zero. Since permutations fix λ, their alternating sum on the λ side cancels the six difference-root factors by the Vandermonde identity. With F=∏_{i≤j}(1−xᵢxⱼ)⁻¹, the remaining alternant extracts the Schur coefficient [s_{tν}](s_{t(μ−λ)}F)=[s_γ](s_{(5t)}F), where γ=(6t,5t,3t,t). By F=Σκ s_{2κ} and Pieri’s rule, this counts even-row partitions b satisfying γᵢ≥bᵢ≥γᵢ₊₁ and |γ|−|b|=5t, with γ₅=0. Set uᵢ=bᵢ−γᵢ₊₁. Then Σuᵢ=t, and every nonnegative quadruple of that sum with parities (t,t,t,0) modulo 2 gives exactly one b: the upper bounds are automatic because every gap γᵢ−γᵢ₊₁ is at least t. Stars and bars therefore gives binom(t/2+3,3) for even t and binom((t+3)/2,3) for odd t, including zero at t=1. The independent exact Steinberg computation gave 0,1,4,10,20,35,56,84,120,165,220,286,364 at odd t=1 through 25."
}

