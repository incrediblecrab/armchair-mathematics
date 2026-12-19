{
  "action": "team",
  "reason": "E₆ is exhausted, but the F₄ near-misses were tested only on selected intervals. Three bounded searches can separate a missed F₄ case from two distinct failure mechanisms: a larger exceptional parabolic eliminating the last detector, or an affine reflection creating a witness without an eligible detector.",
  "hypothesis": {
    "idea": "Test all of finite F₄; test E₈ with maximal parabolics of types D₇ and E₆×A₁; and test affine F₄ with finite F₄ parabolic through quotient rank 40.",
    "why": "Finite F₄ has only 1,152 elements, so no endpoint restriction is needed. The two E₈ quotients have only 2,160 and 6,720 vertices despite imposing seven right descents. Affine F₄ keeps the double bond but adds reflection directions absent from the finite search.",
    "compute": "For each J, realize W/W_J as the orbit of a point with stabilizer W_J. For top w and orbit point p below it, q_w(x_p) equals the number of distinct other points below w related to p by a reflection, minus (ℓ(w)−ℓ(w_J)): the stabilizer contributes exactly ℓ(w_J) reflections, and each moved image determines its reflection uniquely. Propagate positive witnesses down quotient covers. At each marked zero bottom test every upward reflected point, including noncovers, counting it as a detector only if t x_p itself is maximal. Recheck any failure directly in W and report x,w,z and the complete eligible-neighbor degree list."
  }
}
