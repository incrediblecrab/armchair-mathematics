{
  "action": "deepen",
  "reason": "The searches so far leave a basic gap: no complete census of mixed shapes even in small degrees. One Gram matrix per size and parameter tests every source and target, including interior coefficients that neither edge window reaches.",
  "hypothesis": {
    "idea": "A sign failure may depend on the target rather than on a special family of sources. Test every strictly dominated pair through size 12 for k=2,3,4, in increasing size, without filtering by shape.",
    "why": "The search has a finite degree bound. Write n(ρ)=Σᵢ(i−1)ρᵢ. Macdonald inversion gives Pλ(t^k,t)=Pλ(t^(−k),t^(−1)), so its Schur coefficients are bounded at infinity. Only ν≤λ occur, and [Pμ(t)]sν has degree n(μ)−n(ν) when nonzero. Including the integral-form factor gives the bound D=k n(λ′)+n(μ) for the normalized coefficient.",
    "compute": "In each size form the Schur Gram matrix Gαβ=Σρ χα(ρ)χβ(ρ)∏ᵣ(1−t^(kρᵣ))/(zρ∏ᵣ(1−t^ρᵣ)). Orthogonalize in increasing dominance order with unit diagonal to obtain the monic Macdonald basis. Multiply row λ by ∏ₓ[ k arm(x)+leg(x)+1 ]ₜ and convert Schur to Hall–Littlewood P using Kostka–Foulkes polynomials. Use exact rational arithmetic, checking that denominators cancel before scanning coefficients through D. Independently recompute the first negative (λ,μ,k,d) by (4.2); if none occurs, report the completed census and its parameter bounds."
  }
}
