{
  "action": "deepen",
  "reason": "The E₈ test for J=S−{s₇} found a start with just one detector, but examined only top codimensions 1–4. This parabolic has only 6,720 cosets, so every top can be tested without enumerating W(E₈).",
  "hypothesis": {
    "idea": "A deeper top in the same E₈ quotient may leave a positive witness above a zero start while eliminating its last maximal detecting neighbor.",
    "why": "In Bourbaki numbering, J has type E₆×A₁. Identify each coset with p=xω₇ and write x_p for its maximal representative. For top x_u, the exact degree at x_p is 37 plus the number of positive roots α with s_αp≠p and s_αp≤u in quotient Bruhat order. The 37 counts stabilizing reflections; every other reflection counts whether or not s_αx_p is maximal.",
    "compute": "Build quotient Bruhat order by taking the transitive closure of all moves p→s_αp with α positive and ⟨p,α∨⟩>0. For every top u, compute defects and mark all zero starts p below a positive witness. Test each such p against every upward reflection move with s_αp≤u, retaining it as a detector only if s_αx_p=x_{s_αp} and its defect is positive. Distinguish starts with no detecting cover from those with no detector at all. For any failure, output reduced words for x,w,z and independently recount degrees using all 120 reflections for x, z, and every upward maximal neighbor in the interval."
  }
}
