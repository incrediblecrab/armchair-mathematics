{
  "action": "synth",
  "reason": "The 64 semisimple classes already computed for ²E₆(2) can screen every remaining nonparabolic maximal stabilizer. A useful extra test for F₄(2) is that a class moved by an automorphism cannot meet its fixed subgroup, even when the element order occurs there.",
  "hypothesis": {
    "idea": "Every remaining nonparabolic maximal H of ²E₆(2) misses enough element orders or semisimple classes to clear 89/325 without a full subgroup fusion.",
    "why": "If the semisimple part of g has no conjugate in H, then g is a derangement on G/H. This excludes the entire semisimple stratum, not just its odd-order elements.",
    "compute": "List the maximal H and apply the absent-order screen first. For survivors, eliminate semisimple classes using subgroup order spectra and power maps; for F₄(2), also test which projective classes are moved by the graph automorphism. Work modulo the order-three center for compatibility, but sum excluded strata in the simply connected cover with weight |C|₂²/|C|, where C centralizes the semisimple representative. Do not double-count absent orders. Report a rational lower bound for each H; if it falls short, compute the actual missing classes before claiming a violation."
  }
}
