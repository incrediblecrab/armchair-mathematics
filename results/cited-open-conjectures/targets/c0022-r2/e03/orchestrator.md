{
  "action": "extremes",
  "reason": "The diameter-7 code graph shows that an antipodal last layer can make the score drop. The sharper test is whether the drop begins two or more layers before the end. Antipodal covers let us test that using only early cosines.",
  "hypothesis": {
    "idea": "Prioritize realized antipodal covers of large diameter d and small fibre size r. Distance d−2 is the first candidate: its distance penalty shrinks as d grows, and its score can beat both endpoints if u₂ is sufficiently below u₁.",
    "why": "Writing u_j=u_j(θ₁), the antipodal identity u_{d−j}=−u_j/(r−1) for j<d/2 makes the endpoint test exact. An interior distance d−j wins against both endpoints precisely when r(d−j)²>d²(r−1+u_j) and (r−1+u₁)(d−j)²>(d−1)²(r−1+u_j).",
    "compute": "Screen catalogued realized antipodal arrays with d≥5, including Foster. Isolate θ₁ exactly and start with u₁=θ₁/k and u₂=(θ₁²−a₁θ₁−k)/(kb₁); then test every integer 2≤j<d/2 by recurrence. For any strict hit, identify the graph construction and independently verify both inequalities by forward recurrence to layers d−1 and d."
  }
}
