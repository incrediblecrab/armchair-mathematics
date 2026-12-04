{
  "action": "team",
  "reason": "Test a bound on the inverse isomorphism rather than on the slice: if every ambient generator pulls back to degree at most one in w, the transported action has straight-line orbits even when the slice has high degree. In dimension three, just one invariant ambient coordinate would reduce the problem to cancellation for surfaces and an affine-plane fibration over a line.",
  "direction": null,
  "hypothesis": {
    "idea": "For n=3, let D be the transported derivative and Hᵢ=D(Xᵢ). Investigate whether D²(Xᵢ)=0 for all i, together with a slice, forces a nonzero invariant linear form.",
    "why": "If a linear coordinate L is invariant, the cylinder isomorphism respects ℂ[L]. Base change to each residue field and to ℂ(L) then gives surface cancellation problems. In the opposite direction, a quasi-translation with a certified slice has a certified polynomial cylinder; its kernel is a candidate for notP, though absence of linear invariants alone does not distinguish it from a polynomial ring.",
    "compute": "1. Use H(X+tH(X))=H(X) and the slice identity D(s)=1 to seek a nonzero constant vector c with c·H=0; check the precise hypotheses of low-dimensional quasi-translation classifications. 2. Independently prove the reduction from one invariant coordinate: verify flatness and the generic and closed fibers, then isolate the affine-plane-fibration theorem needed to conclude. 3. Test explicit quasi-translations with linearly independent components for a polynomial slice and an intrinsic obstruction in the kernel. Discard any example with c·H a nonzero constant: rescaling c·X already gives a coordinate slice and hence a polynomial kernel."
  }
}
