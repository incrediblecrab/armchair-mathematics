[
  {
    "idea": "Test a bottom row constrained in two columns. Take λ=(W,W−2,W−4,B,2), μ=(W−5,M,2), with W∈{14,18,22}, B∈{5,8}, and M∈{5,⌊W/2⌋}.",
    "why": "Deleting the bottom row leaves an ordinary skew shape. If its entries at (4,5) and (4,6) are u≤v, the exact number of ways to restore the row is binom(t−u+1,2)−binom(v−u+1,2). The second term removes fillings whose last entry is below v. This subtraction is absent from a row attached at a single cell.",
    "compute": "For each of the 12 shapes, compute the strict-chain vector c on [μ,λ] and L=[t]P=Σₖ(−1)^(k−1)cₖ/k. Also compute the relaxed order polynomial retaining only the contact at u. The difference of the two slopes measures exactly what the second column constraint removes.",
    "progress_signal": "A counterexample requires the removed slope to exceed the relaxed slope, not merely to be positive. For a crossing, retain λ, μ and c, and independently check P(t) by the displayed two-entry completion count."
  },
  {
    "idea": "Dilate a small genuinely shifted skew shape in both coordinates. Test width-4 seeds at scales s=3,4 and width-5 seeds at s=3, starting with (4,2,1)/(2) and (5,3,2)/(2).",
    "why": "After dilation an off-diagonal seed cell becomes an s×s square, but a diagonal cell becomes only its upper triangle. This tests the effect of imposing symmetry on many cells simultaneously. Positivity for the unfolded ordinary skew shape does not imply positivity for its symmetric fillings.",
    "compute": "For each seed diagram D, form Dₛ={(i,j): i≤j and (⌈i/s⌉,⌈j/s⌉)∈D}; do this separately to λ and μ before taking the difference. Use seeds of at most 10 skew cells with at least two minima, two maxima and two diagonal cells. The expanded widths are at most 16. Compute c by iterated strict zeta transforms on each interval and test the integer lcm(1,…,n)[t]P, where n is the expanded cell count.",
    "progress_signal": "A negative integer identifies a seed and scale that reproduce the witness exactly. If none occurs, report the number of dilations and the smallest exact slope at each scale; decay alone is not a sign change."
  },
  {
    "idea": "Search pure shapes with gaps in both boundary antichains for dominance of odd descent terms. In T_W={(i,j):1≤i≤j≤W}, take W∈{13,15}, k∈{3,4}. From rank i+j=W+1−k choose an antichain A retaining both endpoints and at least one interior cell, but omitting at least one interior cell. Set B=A+(k,k).",
    "why": "The connected shapes S=↑A∩↓B have common maximal-chain length h=2k+1, but are not complete rank bands. Purity gives an exact cancellation test: varying the gaps changes descent multiplicities while keeping the chain length fixed.",
    "compute": "Use SD_λ=↓B and SD_μ=(↓B)∖↑A, with closures in T_W. For n=|S| and m=n−h, compute the natural-label linear-extension descent polynomial H(z) by ideal DP and expand H(z)=Σⱼγⱼ zʲ(1+z)^(m−2j). Then [t]P=Σⱼ(−1)ʲγⱼIⱼ, where Iⱼ=∫₀¹ xʲ(1−x)^(h−1+j)(1−2x)^(m−2j) dx. Evaluate by rational polynomial integration; pairing x with 1−x shows Iⱼ>0.",
    "progress_signal": "Compare the odd-j and even-j weighted sums exactly. Odd exceeding even gives a negative slope to certify independently by strict chains. Otherwise their ratio identifies which boundary gaps come closest to cancellation without mistaking a small positive coefficient for evidence against the conjecture. The evidence so far favors positivity."
  }
]
