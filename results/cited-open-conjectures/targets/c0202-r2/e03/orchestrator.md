{
  "action": "extremes",
  "reason": "The evidence favors the conjecture. One extreme remains underexplored: at composite lengths, a primitive word can differ from a nontrivial rotation in just two positions, the minimum possible. Such words allow nearly tied rotations without making the predecessor an allowed periodic exception.",
  "hypothesis": {
    "idea": "Test every primitive necklace at n=42,45,60 having Hamming distance two from its rotation by some j with gcd(n,j)≤9.",
    "why": "The family is exhaustive for those shifts: distance two means exactly two bit transitions across all cycles of the position permutation i↦i+j mod n. Exactly one cycle therefore has a single run of ones and a single run of zeros; every other cycle is constant. Varying the run length tests more than single-bit perturbations of periodic words.",
    "compute": "Enumerate those cycle assignments up to rotation, discard proper powers, and deduplicate by first rank r. Let b be the least later first rank among all one-flip neighbor necklaces, or 2^n if none exists. Compute A(T), the number of labeled words whose rotations all have rank ≥T, by cyclic factor avoidance. The exact test A(r+1)>A(b) detects an intervening first rank without a composite-length Burnside correction: each intervening necklace contributes its positive orbit size. On a hit, binary-search the first drop to recover the true successor s. Report nonconstant endpoints, A(r+1)=A(s)>A(s+1), and the minimum Hamming distance over rotations; distinguish a first-word failure from a graph failure."
  }
}
