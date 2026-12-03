{
  "action": "deepen",
  "reason": "In affine B₃, 2,762 zero-defect bases had no positive cover but still had a positive reflection neighbor. The one-coatom search missed no detector; the next test is whether deeper cuts can remove the last detector while preserving positivity above the base.",
  "hypothesis": {
    "idea": "Search every top in a finite Weyl double coset W₀t_λW₀, rather than only the coatoms of its maximum H. Take J empty and exhaust small translation parameters before increasing the radius.",
    "why": "In B₃, |W₀| = 48, so each parameter gives at most 2,304 distinct tops. This tests all cut depths for that parameter using one parent interval I_H. Do not prune a top because its parent lacked detected zeros: cutting changes defects by different amounts at different vertices.",
    "compute": "Enumerate dominant λ=(a,b,c) with 0≤c≤b≤a and even coordinate sum, starting with a≤4. For each distinct w=u t_λ v, restrict the reflection graph of I_H to I_w. At each zero x, test all upward reflection neighbors for positivity, then independently test whether [x,w] contains a positive z. For any hit, recompute I_w from reduced-word subwords and report reduced words for x,z,w, every upward neighbor of x with its degree, and d_w(z)>ℓ(w). Otherwise report the largest fully exhausted radius and the number of distinct tops tested."
  }
}
