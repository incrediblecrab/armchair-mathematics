{
  "action": "deepen",
  "direction": "bound",
  "reason": "Test cancellation for separated slices in the first open dimension: s=f(x₁,x₂)+g(x₃,x₄), with no degree bound. The cylinder controls the Euler characteristic of every fiber, and separation turns that constraint into a test on the two plane polynomials individually.",
  "hypothesis": {
    "idea": "Prove that one summand has an affine-line fiber. Abhyankar–Moh–Suzuki then makes that summand a coordinate, and adding the other summand is a shear.",
    "why": "Let a and b be the compactly supported Euler characteristics of the generic fibers of f and g. For generic c, the exceptional values of f and the reflected exceptional values of g are disjoint. Integrating over t=f(x₁,x₂) gives χ(s⁻¹(c))=ab+(1−a)b+a(1−b). The cylinder gives χ(s⁻¹(c))=1, so (1−a)(1−b)=0.",
    "compute": "Handle constant summands separately. Isolate the finite exceptional-value calculation as a Lean lemma. For the summand with generic Euler characteristic 1, use generic monodromy transitivity: its smooth generic fiber components have equal Euler characteristic, so their number divides 1. The connected fiber then has genus zero and one puncture. Track the geometric inputs explicitly rather than counting a conditional Lean theorem as cancellation."
  }
}
