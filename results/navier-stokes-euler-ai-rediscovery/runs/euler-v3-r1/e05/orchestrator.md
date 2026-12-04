{
  "action": "deepen",
  "direction": "bound",
  "reason": "Look for a signed estimate that persists in time for one Euler solution. The radial pressure tests had no fixed sign, but equatorial reflection turns the swirl source in the meridional vorticity equation into a boundary flux of fixed sign.",
  "hypothesis": {
    "idea": "On an equatorially symmetric classical axisymmetric branch, set Γ = r uθ and q = ωθ/r. For smooth f ≥ 0 vanishing near zero, define F(s) = ∫₀ˢ 2a f(a) da. Test the balance d/dt ∫_{r,z>0} q f(Γ) r dr dz = −∫₀∞ F(Γ(r,0,t))/r³ dr.",
    "why": "The identities DₜΓ = 0 and Dₜq = r⁻⁴ ∂z(Γ²) make the weighted source an exact z-derivative. Since F ≥ 0, the moment is monotone. Choosing f to select material with nonzero swirl also avoids the axis and spatial infinity on compactly supported swirl branches.",
    "compute": "Prove the integrated balance with its boundary terms justified. For a transported equatorial interval [a(t),b(t)] carrying Γ ≥ g > 0, derive the flux lower bound F(g)(a(t)⁻² − b(t)⁻²)/2. Then test whether the signed moment controls inward strain via axisymmetric Biot–Savart, or construct admissible data showing why that comparison fails. Do not assume the interval halves or retains its relative width."
  }
}
