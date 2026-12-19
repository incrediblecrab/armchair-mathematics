{
  "action": "deepen",
  "reason": "No counterexample is verified. The unique reducible cubic case has a constraint not used in the Artinian searches: partitioning the 101 reduced points gives an exact Hilbert-function identity whose correction term must itself be an Artinian Hilbert function.",
  "hypothesis": {
    "idea": "At (d,m,r)=(4,4,20), a 101-point set T with finite quartic base and unique cubic F=LQ has H_T(4)≥51, one more than a counterexample permits.",
    "why": "Work before Artinian reduction. A repeated factor of F would give a degree-at-most-two equation on the reduced set T. Put U=T∩V(L) and B=T\\V(L). Then I_B(2)=span(Q): multiplying any quadric through B by L gives a cubic through T. For the disjoint partition T=U∪B, the ideal-intersection exact sequence gives H_T(k)=H_U(k)+H_B(k)−h_C(k), where C=R/(I_U+I_B). Crucially, C is a graded quotient of R/(I_B,L), whose Hilbert function is ΔH_B because L misses B.",
    "compute": "Enumerate component profiles with |U|+|B|=101 using (4,4,4) linkage on the hyperplane and (2,4,4,4) linkage on the quadric. Impose H_T(0..3)=(1,5,15,34) and H_T(4)≤50. Require the resulting h_C to satisfy Macaulay growth and the quotient bounds from both R/(I_B,L) and R/(L,Q). Repeat with L and Q exchanged, keeping the same number of points on their intersection. An empty profile list excludes this branch; a surviving profile is not a counterexample without explicit points and an exact rank certificate."
  }
}
