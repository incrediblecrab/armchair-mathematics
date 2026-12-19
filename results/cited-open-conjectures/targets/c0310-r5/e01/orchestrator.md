{
  "action": "swarm",
  "reason": "Homogeneity reduces the search to one variable without losing any coefficient. Independent searches can test high-order cancellation in solid minors and gaps in non-solid minors; neither family alone settles the claim.",
  "hypothesis": {
    "idea": "Look for a negative coefficient in a minor whose determinant terms nearly cancel, starting with consecutive indices and then introducing gaps.",
    "why": "Set t=a and b=1. Every determinant term has degree D=sum(I)+sum(J) before specialization, so [t^k] of the specialized minor is exactly [a^k b^(D-k)] of the original. Symmetry gives identical coefficients at k and D-k.",
    "compute": "Form q_m(t)=product_{h=1}^m(h*t+m+1-h). In parallel: exhaust all equal-size I,J within {0,...,7}; scan larger consecutive minors I=(0,...,r-1), J=(s,...,s+r-1) and variants with gaps in either list; and probe larger ranks by computing low-degree coefficients modulo t^9, where q_m(0)=m! simplifies the calculation. Use exact arithmetic. For any negative coefficient, report I,J,k,D and independently recompute the coefficient from the defining product and determinant."
  }
}
