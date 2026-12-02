{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. Rather than extend the corank-three search by one element, test corank four, where three large planes can share a line. A paired construction keeps all three plane sizes fixed while changing whether their distinguished outside points are collinear.",
  "hypothesis": {
    "idea": "Let N contain every nonzero column of F₂⁴ once. On the line L=span(e₁,e₂), give e₁,e₂,e₁+e₂ total multiplicities a₁,a₂,a₃. Give e₃,e₄,e₃+e₄+δ total multiplicities b₁,b₂,b₃, respectively, and leave all other multiplicities at one. Compare M=N* for δ=0 and δ=e₁.",
    "why": "Each plane through L contains exactly one distinguished outside point in either construction. Those three points form a circuit for δ=0 and are independent for δ=e₁. Thus the comparison changes incidences outside the shared line without changing the multiplicities or the sizes of the three planes. The corank-three certificates do not constrain this comparison.",
    "compute": "Start with a₁=a₂=a₃=a and b₁=b₂=b for 1≤a,b≤4, then split the multiplicities in pairs with the closest gamma roots. Compute H* by defining inversion on dual flats: their complements are subsets of N with no coloops in the restriction. Group subsets by the number chosen from each parallel class and weight inclusions by products of binomial coefficients. Use exact squarefree decomposition and Sturm counts on the whole polynomial; close roots or a difference between the paired polynomials are not counterexamples."
  }
}
