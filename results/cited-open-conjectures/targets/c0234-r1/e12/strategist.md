[
  {
    "idea": "Test (k,q)=(30,5) exhaustively for absence of a 34-cycle using short closed-walk traces.",
    "why": "For n=17 the odd-half test makes cyclic edge weights exhaustive: the two path continuants in A12/u+A21/v give internal weights e_i=1/(h_i h_{i+1}) and closing weight e_17=(h_2⋯h_16)/v. Closure is equivalent to vanishing of all eight nonconstant matching sums. Homogeneity permits fixing one weight to 1.",
    "compute": "On the directed 17-cycle put W[i,i+1]=1 and W[i+1,i]=e_i. By Newton identities, the first four matching sums vanish iff tr(W²), tr(W⁴), tr(W⁶), tr(W⁸) vanish over F5. Each trace contribution uses at most four consecutive edges. Fix two three-edge separators leaving gaps of five and six edges, with the normalized edge in a separator. For each separator assignment, join gap fillings by complementary four-trace signatures, accounting once for separator-only terms. This takes 4⁵(4⁵+4⁶)=5,242,880 table entries before joins. Check matching sums five through eight on every joined pair.",
    "progress_signal": "The unfiltered join must account for exactly 4¹⁶ normalized words. Publish reproducible survivor counts through the eighth sum: zero certifies girth greater than 34; otherwise reconstruct one word and replay (1)."
  },
  {
    "idea": "At (46,4), test whether reversal combined with field conjugation supplies a 50-cycle, without imposing any run pattern.",
    "why": "Index the 25 weights cyclically and normalize e_0=1. The involution e_i ↦ e_{−i}² preserves closure. At a fixed point every matching sum lies in F2, although the weights range over F4. This tests the next F4 gap with only 12 binary-valued closure conditions.",
    "compute": "Enumerate all 3¹²=531,441 choices of e_1,…,e_12 with e_{−i}=e_i². Compute the cycle matching polynomial by conditioning on whether edge 0 is used and applying the path recurrence F_j=F_{j−1}+t e_j F_{j−2}. Require the result to equal 1. If the fixed-point search is empty, encode the unrestricted recurrence in Boolean SAT using e_{−i}=d_i e_i² with each d_i independently ranging over F4*; this parametrization omits no normalized word.",
    "progress_signal": "A passing word replayed under (1) settles this gap in favor of equality. Zero fixed points excludes only the symmetry; only a checked unrestricted UNSAT proof would certify a counterexample. A timeout does not change the existing evidence favoring equality."
  },
  {
    "idea": "Test (28,11) for a 32-cycle by turning the even matching problem into nilpotence of an eight-site directed cycle Laplacian.",
    "why": "Write alternating weights as a_i,b_i. The perfect-matching condition is ∏a_i+∏b_i=0. Under that balance, the cycle matching polynomial equals det(x²I−L), where (Lf)_i=a_i(f_i−f_{i−1})+b_i(f_i−f_{i+1}): the two winding terms in the bipartite determinant cancel. Thus the unrestricted target is exactly det(yI−L)=y⁸ with all rates nonzero.",
    "compute": "First test Laplacians with distinct site labels x_i satisfying Lx=1 and L(x²)=A x+B, with squares taken entrywise. Normalize x_0=0,x_1=1 by affine relabeling and common rate scaling. There are 60,480 ordered choices of the other six labels and 121 choices of (A,B). At each site the two equations uniquely determine a_i,b_i because its two neighbor labels differ. Reject zero rates, then check product balance and the full characteristic polynomial over F11.",
    "progress_signal": "A surviving rate vector gives the 16 weights from which to reconstruct and replay (h,−h). If all 7,318,080 cases fail, that excludes only the stated label condition; a counterexample requires ruling out the unrestricted balanced nilpotent Laplacian."
  }
]
