{
  "action": "swarm",
  "reason": "The first round should test both small trees without structural assumptions and large trees where the two leading eigenvalues can be too close for floating-point subtraction.",
  "hypothesis": {
    "idea": "Join two rooted trees by a long path. Test identical nonstar ends first, then unequal ends whose leading eigenvalues nearly coincide.",
    "why": "Identical ends give competing localized modes. Replacing a star may lower the spectral radius but also reduce the leading eigenvector's amplitude at the attachment vertex. The question is whether that tradeoff helps at fixed total order.",
    "compute": "In parallel, enumerate all nonisomorphic trees through a feasible small order; scan pairs of identical small rooted trees over increasing connector lengths; and scan unequal rooted pairs with closely matched leading modes. Compare each candidate against every C(k,n-2k), not just the star-ended tree with the same connector length. For any apparent winner, record its edge list, compute exact characteristic polynomials by leaf deletion, and use Sturm counts to isolate the two largest roots tightly enough that the candidate's gap upper bound is below every comet's gap lower bound."
  }
}
