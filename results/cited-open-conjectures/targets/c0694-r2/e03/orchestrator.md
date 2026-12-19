{
  "action": "synth",
  "reason": "The unrestricted case n=25 can be ruled out. Let Y=S₉×S₄⁴. On the rational permutation module of S₂₅/Y, Young’s rule gives only shapes dominating (9,4,4,4,4). All strictly dominate (5⁵), so their content sums are strictly greater than its content sum, zero. Thus the transposition sum T is invertible on this module. Counting a full complement in each right-Y coset would give an integer vector x with Tx=|Y|·1, whose unique solution is x=(|Y|/300)·1. This is impossible: 5 divides |Y| exactly once. Focus next on n=16, where the existing 151-orbit calculation can test a much broader construction than it originally tested.",
  "hypothesis": {
    "idea": "Test right-H invariance without assuming left-H invariance: count selected right cosets inside each H-double coset instead of selecting whole double cosets.",
    "why": "Every right-H-invariant complement can be left-translated so its even half contains H. This pins one count exactly. The resulting 151 integer equations are necessary for the entire 32,432,400-column search, unlike the earlier binary double-coset equations.",
    "compute": "For each double coset D put q_D=|D|/|H|. Using the existing row multiplicities M[R,D], form B[R,D]=q_R M[R,D]/q_D, the integer number of rows in R incident to one column in D. Solve Bz=q with integer bounds 0≤z_D≤q_D and z_H=1. If infeasible, extract an exact contradiction. If feasible, refine the orbits along a left-subgroup chain, requiring child counts to sum to their parent counts and retaining alternative feasible parent vectors when branching. Only a binary lift whose selected right cosets cover every odd row exactly once counts as a counterexample."
  }
}
