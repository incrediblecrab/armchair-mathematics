{
  "action": "deepen",
  "direction": "bound",
  "reason": "Test the ternary candidate W by rank-one perturbation. Its norm decay gives a noninteger entire-function order, and its weak returns can force that same order for scalar matrix coefficients. Together these give a spectral test for an orbit annihilator without requiring compactness of minimal-vector residuals. Neither Lean answer is established.",
  "hypothesis": {
    "idea": "For nonzero x,y, let D(z)=1−z⟨y,(I−zW)⁻¹x⟩. Prove the dichotomy: either D≡1 and y annihilates the polynomial orbit of x, or W+x⊗y* has infinitely many distinct nonzero eigenvalues. Thus even one nonzero rank-one perturbation with finite nonzero spectrum would disqualify W as a counterexample.",
    "why": "The formula for ‖Wⁿ‖ gives order at most ρ=3 log(3)/(2 log(2)). If ⟨y,Wᵏx⟩≠0, the weak return −3X_m²⇀I gives a matching coefficient lower bound along n=2·3ᵐ+k. Then D has order exactly ρ, strictly between 2 and 3. A finite-order entire function with finitely many zeros is a polynomial times an exponential of a polynomial, so cannot have that order. The rank-one resolvent identity identifies the zeros with reciprocals of nonzero eigenvalues.",
    "compute": "First prove the coefficient lower bound and the determinant dichotomy. Then test perturbations with x and y supported on different first-digit cylinders but depending on infinitely many tail digits: eliminate the three head blocks to obtain a scalar determinant recursion. Require control on expanding disks before drawing any conclusion about its zero count; finite-section eigenvalues alone do not suffice."
  }
}
