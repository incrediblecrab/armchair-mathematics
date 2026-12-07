{
  "action": "team",
  "reason": "Split the three remaining positive-line branches at a=8. Each nef candidate with negative Euler score but zero volume can supply a new linear cut valid in all three searches, rather than excluding only that candidate.",
  "hypothesis": {
    "idea": "Test (h,c)=(5,2), (6,2), and (6,3) separately on the freely extended Fano dual. In the last branch require a unique height-three line. In all three exclude the already exhausted pairwise-spanning heavy triples.",
    "why": "Fix an integral ample class A. For each nef candidate N with N⁴=0, take the largest k≤3 with deg(NᵏA⁴⁻ᵏ)>0 and set C=NᵏA³⁻ᵏ. Then N·C=0 but A·C>0. On the characteristic-two realization, any big nef B is numerically εA+E with ε>0 and E effective. Since C is a product of nef divisors, E·C≥0. Thus every integral big nef B satisfies B·C≥1: the cut removes N without losing a counterexample.",
    "compute": "Enumerate up to automorphisms with Q≤−1, weighted interval packing, and the 952 known cuts. Share each new cut and its symmetry orbit across branches. For a survivor, require explicit integral heights, rational witnesses on every interval, exact positive Chow volume, and an independent LLPP Euler calculation. If a branch is exhausted, report its orbit counts and exclusions."
  }
}
