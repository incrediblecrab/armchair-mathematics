[
  {
    "idea": "Break spherical symmetry on both sides in affine G₂. Take J empty, p the maximum of W₀t₋λW₀, and w = upv, where u,v are finite Weyl group elements of lengths 1 or 2. Test λ with fundamental coweight coordinates (1,1), (2,1), and (1,2).",
    "why": "The spherical results favor lookup, but trimming p can erase a positive neighbor without erasing a positive vertex farther up. There is an exact measure: for h ≤ w, q_w(h) = q_p(h) + ℓ(p) − ℓ(w) − |N_p(h) outside [e,w]|.",
    "compute": "Build each full interval [e,p] by subwords. Generate every downward reflection edge by deleting one letter from a reduced word for its upper endpoint, retaining products even when the resulting word is not reduced. For each trim with ℓ(w) = ℓ(p) − ℓ(u) − ℓ(v), use the displayed identity to compute all defects.",
    "progress_signal": "Among zero vertices x below a positive vertex, minimize the number of positive upward reflection neighbors of x. A minimum of zero certifies failure; save reduced words for x,z,w, a chain x ≤ z with q_w(z) > 0, and exact degrees at x and every upward neighbor."
  },
  {
    "idea": "Look for a delayed rise from a split finite dihedral slice in the compact hyperbolic triangle group with m_ab = 4, m_bc = 6, m_ac = 2 and J empty. Target the nonstandard subgroups D = c⟨a,b⟩c and D = a⟨b,c⟩a.",
    "why": "These overlapping finite braids are absent in universal rank three. By Propositions 3.2–3.3, if q_w(y) = 0 and a D-slice contributes +1 along y → z, then q_w(z) > 0. The question is whether a lower cover x of y can miss every positive vertex by one reflection.",
    "compute": "Enumerate all tops through length 12 using integer simple-root matrices, then extend to 14. In each full interval, partition vertices into left D-orbits. Find edges y → z with q_w(y) = 0 whose degree within the orbit increases by one. For each lower cover x of y, inspect its degree and every upward reflection neighbor in the full interval.",
    "progress_signal": "Count split-slice rises having a zero lower cover x of y, separately from rises having no such cover. Only the former can certify this mechanism: all upward neighbors of x must have degree ℓ(w), while the recorded z has larger degree."
  },
  {
    "idea": "Join two finite B₃ degree-rise examples inside affine B₃. Use m_ab = m_db = 3, m_bc = 4, all other pairs commuting, and J empty. Search common upper bounds of p_a = b·w₀(⟨a,b,c⟩) and p_d = b·w₀(⟨d,b,c⟩).",
    "why": "Table 1 and Lemma 6.1 give both length-eight seeds the same exact signature: degree 8 at e and 9 at b. Neither is a failure. A common upper bound introduces vertices supported on both a and d. A positive such vertex z exactly two ranks above x cannot itself be a reflection neighbor of x, by length parity.",
    "compute": "Enumerate common upper bounds w through length 14; the Demazure product of cadbcadbcad supplies one by length 11, since deleting either outer generator a or d gives the other seed's reduced word. Recompute full-interval degrees, rather than assuming seed defects persist. Find positive z supported on both a and d and enumerate the Bruhat diamonds [x,z].",
    "progress_signal": "Keep diamonds where x and both middle vertices have degree ℓ(w). Then list every other upward reflection neighbor of x, including length jumps. If all have degree ℓ(w), the diamond gives an explicit order certificate and z supplies the positive defect."
  }
]
