{
  "action": "deepen",
  "direction": "notP",
  "reason": "Search over Fourier coordinate systems of realizable Boolean gates. An invertible parity substitution preserves Booleanity but can turn large higher-order coefficients into singletons. The earlier affine-dimension cutoff leaves this route open for support rank at least six.",
  "hypothesis": {
    "idea": "Start with truth tables formed by switching between two small Boolean gates on overlapping sets of parity inputs. Compute their Walsh spectra exactly. Allow multiplication by a character, which translates the spectrum by a mask c. Choose independent translated support masks v_i as the intended singleton axes, with positive integer weights r_i; give the remaining axes weight zero.",
    "why": "For fixed axes and weights, the remaining search is exact: find a binary linear map T with T(v_i)=e_i and with sum_{i:T(s)_i=1} r_i² ≤ D for every translated support mask s. The v_i together with a basis of ker T form a coordinate system realizing precisely those costs. Thus a gain sum_i |f̂(v_i+c)|r_i > √D is a realizable weighted violation, not a relaxed spectrum.",
    "compute": "Begin at 8–12 inputs with unit active weights. For each candidate axis set, first test support masks in its span: their images are forced. For each remaining coset, intersect the allowable Hamming balls for its image offset; reject empty intersections, then solve the XOR consistency equations between offsets. Try weights 1 and 2 next. For any hit, export the truth table, full basis and exact squared-gain comparison for the delayed-substitution proof."
  }
}
