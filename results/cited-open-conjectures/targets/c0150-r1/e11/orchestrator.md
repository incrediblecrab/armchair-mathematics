{
  "action": "synth",
  "reason": "The path recurrence gives a uniform bound that can close the spider case at every order, not just extend the cutoff of 64. The same bound tells us which two-hub constructions to exclude from the next collision search.",
  "hypothesis": {
    "idea": "For every primitive r-th root ζ and every k<r, S_{P_k}(ζ) is nonzero. This would distinguish spiders from one another and make products of path specializations uniquely determine their path-length multiset.",
    "why": "Take ζ=exp(2πi/r), d=|1−ζ|, and F_j=(1−ζ)^j S_{P_j}(ζ). The logged recurrence becomes F_j=F_{j−1}+Σ_{s=2}^j w_s F_{j−s}, with |w_s|=d^s/|1−ζ^s|≤d^{s−1} for s<r. For r≥38, d<1/6. Starting with F_0=F_1=1, induct on |F_j/F_{j−1}−1|≤1/2: the preceding ratio bounds make the new error at most Σ_{h≥1}(2d)^h<1/2. Thus no F_j vanishes; conjugacy covers every primitive root.",
    "compute": "Verify the remaining 2≤r≤37, k<r by exact cyclotomic remainders, then apply the spider residue identity. For products of paths, the pole order at a primitive root of the largest path order gives its multiplicity; cancel those factors and repeat. In particular, regrouping a fixed pool of four arms across two adjacent trivalent hubs cannot give a counterexample: retaining the central edge gives identical terms, and deleting it leaves two paths whose unordered orders distinguish inequivalent pairings. Direct the remaining search to all four-leaf trees through order 55, comparing globally across arm inventories, hub distances, and spider versus two-hub shapes. Verify any modular tie by canonical codes and exact D_n S_T numerators."
  }
}
