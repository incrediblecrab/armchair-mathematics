{
  "action": "deepen",
  "reason": "Test 35, the smallest unresolved modulus. A strict counterexample must have H>2/3, so some distinct translate differs from B by at most five additions: otherwise H≤34/64<2/3. This gives an exhaustive search without enumerating every subset.",
  "hypothesis": {
    "idea": "Every B at modulus 35 that survives the mean bound admits a binary basis certificate, as happened at 31 and 33. Test this without assuming symmetry of the family or the certificate.",
    "why": "Multiplication by a unit normalizes the close shift to t=1, 5, or 7. Along the cycles of x↦x+t, the indicator of B changes exactly 2|(B+t)∖B| times in total. Thus every survivor occurs among masks with 2, 4, 6, 8, or 10 changes for one of three shifts.",
    "compute": "Enumerate even-sized sets of change edges on each cycle, with both starting bits. For each t, audit the raw count at 2d changes against the coefficient of z^(2d) in ((1+z)^ℓ+(1−z)^ℓ)^g, where g=gcd(t,35) and ℓ=35/g. Deduplicate under affine maps and complementation; compute H exactly over distinct translates. For 3H>2 try order-5 and order-7 equivariant bases, then unrestricted bases, verifying all 35 translate ranks. For any residual class, test both B and its complement with exact signature tails and second-pin splits. Report a disproof only with explicit maximal omissions, a covering shift for every pair, and an exact downset count above 2^(35−|B|)."
  }
}
