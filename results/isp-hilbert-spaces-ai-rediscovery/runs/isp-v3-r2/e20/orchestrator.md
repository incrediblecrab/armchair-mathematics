{
  "action": "deepen",
  "direction": "bound",
  "reason": "The single-power classification does not decide whether a sum of powers has dense range. Test the boundary series by eliminating ternary digits exactly, without dropping carries. A nonzero adjoint kernel would rule out W as a counterexample; dense range would rule out only this witness.",
  "hypothesis": {
    "idea": "For the boundary series A = 2W + ∑_{j≥1}(j+1)^(−1/p)W^(3^j)/r_j, every term after 2W acts as the same tail operator D on all three first-digit fibers. In the block convention W(x₀,x₁,x₂) = (Vx₂, ax₀, −ax₁), the equation A*y = 0 is equivalent to ((D*)³ − 8a²V*)y₀ = 0, with y₁ = −D*y₀/(2a) and y₂ = −(D*)²y₀/(4a²).",
    "why": "The reconstruction formulas retain the norm cost that a determinant alone loses. Since 1 is cyclic for W and A commutes with W, any nonzero ker A* contains a witness normalized by ⟨1,y⟩ = 1. This gives a fixed quantity to compare with the reconstruction cost at every depth.",
    "compute": "Derive the next digit elimination for the reduced operator, retaining the mixed powers in D³. Track the least reconstruction norm compatible with ⟨1,y⟩ = 1. Divergence would prove dense range; for a kernel, require uniformly bounded normalized trials whose A* residuals tend weakly to zero against every cylinder, so a weak limit gives an actual witness."
  }
}
