{
  "action": "deepen",
  "reason": "The shared root-separating cuts are evidence for the two-fiber family, not a universal interlacer: for fixed rank r, the full flag count of PG(r−1,q) and γ₀=q^{r(r−1)/2} have the same leading term, so Q/γ₀ tends to y^d. Test a construction that couples two independently varying flag distributions rather than another fiber overlap.",
  "hypothesis": {
    "idea": "Test the ordered matroid free product M □ N with M=PG(a−1,p) and N=PG(b−1,q). Its rank on A∪B is min(r_M(A)+|B|, a+r_N(B)). Vary p and q independently to look for a root collision where the two rank bounds exchange control.",
    "why": "The rank formula gives an exact compression. Flats not containing all of M are precisely (F,B) with F a proper M-flat and |B|−r_N(B)<a−r_M(F). Their lower intervals are [0,F] × Boolean(|B|). All remaining flats are (E_M,G) with G an N-flat. Thus even very different field sizes can be tested without enumerating either geometry.",
    "compute": "Start with 2≤a,b≤9 and p=2^u, q=2^v for 1≤u,v≤8. For each k-flat G of N, count its j-subsets of rank t by Gaussian-binomial Möbius inversion of binom((q^k−1)/(q−1),j); only j≤a+b−1 is needed for lower-type flats. Use these multiplicities in the logged incidence solve CH*=Z(−x), and cross-check a small case by direct flat enumeration. Test Q exactly by Sturm; for any failure report (a,b,p,q), the integer H*, and a square-free root-count certificate."
  }
}
