{
  "action": "deepen",
  "reason": "The fan obstruction disappears if a covering block may contribute more than one member. In the 11-gon, the fan orbit paired with any five-ear orbit has exact intersecting maximum 7, attained by every ear star. This gives a concrete starting block for an unrestricted upper-bound certificate.",
  "hypothesis": {
    "idea": "Fractionally partition the 442 rotation orbits into small bundles whose intersecting maximum equals their contribution to a fixed ear star. This uses rotation to organize the certificate, not to restrict the family.",
    "why": "For the starting block, let I be the selected fan centers, J the selected shifts of a five-ear triangulation, and E its five ear centers. Compatibility forces J to avoid I−E. If I and J are nonempty, Cauchy–Davenport modulo 11 gives |I−E|≥|I|+4, hence |I|+|J|≤7. Either orbit alone contributes at most 5 because consecutive rotations are chord-disjoint. An ear star attains 2+5=7.",
    "compute": "For each singleton and pair of orbits, let b be the sum of their representative ear counts. On the at most 22 chord masks, test exactly whether b+1 pairwise-intersecting masks exist. Retain bundles where none exist and solve for nonnegative rational bundle weights summing to 1 at each orbit. Such weights certify the global bound 1,430. If pairs do not suffice, use the infeasibility dual to prioritize triples and larger bundles. A local excess is not a counterexample; only report one after verifying 1,431 distinct masks with no zero-AND pair."
  }
}
