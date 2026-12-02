{
  "action": "extremes",
  "reason": "The simple rank-three search ruled out two 12-point lines on 15 elements because they would share nine points. A parallel class of size nine makes exactly that overlap possible. This tests the obstruction behind the nonreal relaxed example without assuming its polynomial survives the change.",
  "hypothesis": {
    "idea": "Test M=N* where N is a rank-three pencil with a heavy common point. Start with k≥2 lines through one point, with p_i≥2 other points on line i and every off-line pair spanning a two-point line. Replace the common point by h parallel copies. Start at (h;p₁,p₂)=(9;3,3), which gives two 12-element rank-two flats on 15 elements.",
    "why": "The previous histogram formula does not apply: deleting one copy of the common point can leave the rank unchanged. Varying h while holding the pages fixed isolates the effect of overlap; varying page imbalance and adding a third page tests whether that effect depends on having just two large flats.",
    "compute": "Index subsets S by their counts in the hub and each page. Retain S exactly when deleting any one selected element preserves rank, so S is cyclic and its complement is a dual flat. Put ν(S)=|S|−rk_N(S). Compute f(∅)=1 and f(S)=(−x)^ν(S)−Σ_{T⊊S cyclic}(−1)^d(1+x+⋯+x^d)f(T), d=ν(S)−ν(T), weighting each count vector for T by the product of the binomial choices within groups. Then f(E)=H*_M. Sweep h and page sizes from the seed, using exact square-free Sturm counts. For any hit, reproduce f(E) independently from the labeled flats and report the parameters, polynomial, and root count."
  }
}
