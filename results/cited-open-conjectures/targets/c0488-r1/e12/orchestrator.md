{
  "action": "deepen",
  "reason": "The evidence favors equality, but the shadow-11 flag has an untested consequence: the splits for different hyperplanes must vary together. Differentiating that family forces quadratic socle classes in the generic section, a constraint that independent split tests miss.",
  "hypothesis": {
    "idea": "For a generic linear form L, set K_L={q in R₂ : Lq lies in T}. At shadow 11 its dimension is 1 or 2. On the open set where this dimension is constant, extend each q to a local section q(L). Differentiate (L+tv)q(L+tv) in T and reduce modulo L: this gives v̄q̄ in T̄ for every direction v. Thus every independent nonzero restriction q̄ is a degree-two socle class of C=R/(L,T).",
    "why": "If Q is the image of K_L modulo L and e=dim Q, then Hilb(C)=Hilb(C/(Q))+e z² exactly. This replaces a loose growth bound by a smaller quotient with specified quadrics. It tests a necessary condition on the whole cubic system, not just one ordering of seven generators.",
    "compute": "Recompute the shadow-10 and shadow-11 splits with this identity, starting with the displayed flag. Do not assume e=dim K_L. If restriction loses rank generically, a moving L²h lies in T. When h̄≠0, the coefficient of t² modulo L gives v̄²h̄ in T̄ for every v. Outside characteristic two these span ten cubics with common factor h̄; T̄ has dimension at most eleven, so it cannot have height four. Treat characteristic two and the moving L³ case separately. Report exclusions only for the characteristics and flags actually ruled out."
  }
}
