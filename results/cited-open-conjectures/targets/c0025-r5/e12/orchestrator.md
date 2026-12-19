{
  "action": "deepen",
  "reason": "The \(A_5A_1\) subsystem contains elements of order 31 in split E₆(2) and 11 in twisted E₆(2), so the respective missing-prime-pair tests do not settle its normalizer. The 27-dimensional module gives a stronger test without requiring a subgroup fusion table.",
  "hypothesis": {
    "idea": "Test whether either full subsystem normalizer gives a counterexample, using the eigenvalues on the 27-dimensional module to identify classes that miss the stabilizer.",
    "why": "On the subsystem, the module has constituents Λ²V and V* ⊗ W, where V and W are the natural modules of dimensions six and two. Thus the spectrum is constrained even at orders that occur in the stabilizer.",
    "compute": "Work in the simply connected cover with the full preimage of the stabilizer. Enumerate its odd-order spectra, including any extra normalizer cosets. For each ambient semisimple class s with absent spectrum, add |C(s)|₂²/|C(s)| to the derangement floor; this counts every element with semisimple part conjugate to s. If the floor is below 89/325, resolve the remaining classes by actual fusion, not spectral agreement alone. Report a counterexample only with the exact missing-class sum and a strictly negative value of 325D−89|G|."
  }
}
