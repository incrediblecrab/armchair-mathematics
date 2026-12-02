{
  "action": "extremes",
  "reason": "The projective examples show that roots can collide at −1 in a limit without leaving the real axis. Test how that collision splits when two truncated branches grow at different rates and are truncated again. The earlier single-truncation certificates do not cover this case.",
  "hypothesis": {
    "idea": "Write P_d(q)=PG(d−1,q) and test M=Tr₉(Tr₅(P₄(q₁)⊕P₃(q₂)) ⊕ Tr₆(P₄(q₃)⊕P₄(q₄))), with qᵢ=2t^{aᵢ}, t=2ᵏ, and aᵢ∈{0,1,2,3}. Zero exponents keep selected geometries fixed while the others grow.",
    "why": "Flags can reach either inner truncation top, but cannot reach both before the outer top. If these competing flag contributions make the degrees in t of consecutive gamma coefficients fail concavity, Newton’s inequalities rule out real-rootedness for all sufficiently large k. Even if the degrees are concave, a rescaled limiting polynomial can detect a nonreal pair.",
    "compute": "Compute G_t(z)=Σgⱼ(t)zʲ exactly: use Gaussian binomials for projective flat counts, multiply counts at direct sums, and at each truncation retain flats below the cutoff and add a single top with the new rank. For each exponent tuple, test degree concavity and form the polynomial of leading coefficients on each upper Newton-hull edge. Use exact Sturm counts on those edge polynomials after removing monomial factors. Prioritize any failure, then repeated edge roots, for specialization at t=2,4,8,… . Report a counterexample only at an explicit finite tuple, with H* recomputed by the reduced signed-kernel recurrence and a square-free Sturm certificate of a nonreal root."
  }
}
