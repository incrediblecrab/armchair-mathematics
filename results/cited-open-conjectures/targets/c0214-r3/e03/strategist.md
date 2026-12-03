[
  {
    "idea": "Test a fence with one extra leaf at a branch point. For w=E^a N^b E^c N^d E^e N^f with exponents in {1,3,6}, set h=1+b+d+f. Start at (h,h), step east to (h,h+1), then follow w, with N decreasing the row index. Add the cell (h+1,h+1). Test widths above 9. The strict endpoints are λ_i=max(column in row i)−i+1 and μ_i=min(column in row i)−i, dropping trailing zeros.",
    "why": "Deleting the added cell gives an ordinary ribbon, whose positivity is known. Adding it creates a degree-three vertex without creating a 2×2 square. This isolates a single shifted feature that the fence theorem does not cover, without using a staircase attachment or a thick band.",
    "compute": "For each alphabet size t, condition on the value s at (h,h+1). Its western neighbor has s+1 choices and the added leaf has t−s choices. Initialize v[s]=(s+1)(t−s), apply prefix sums for E and suffix sums for N along w, then sum v to get F(t). There are at most 729 shapes and D=|w|+3≤39 cells. From F(0),…,F(D), compute [t]F=Σ_{k=1}^D (−1)^(k−1)Δ^kF(0)/k exactly.",
    "progress_signal": "A negative sum gives a certificate consisting of w, its endpoints, and the integer forward differences. If all sums are nonnegative, the single branch is ruled out as a source of a negative linear term throughout this grid."
  },
  {
    "idea": "Test whether summing over a unique minimum introduces a negative Bernoulli contribution. Set λ₈=1 and λ_i−λ_{i+1}=1 except at i=2,4,6, where each gap is independently 2 or 3. Take μ=(h,h−1,…,1) for h=3,4,5. These 24 shapes have four maximal cells and retain three to five diagonal cells.",
    "why": "The unique minimum is m=(1,h+1). Removing it leaves a skew shape Q with two incomparable minima, not another forced chain. Conditioning on m gives F_{λ/μ}(t)=Σ_{s=1}^t F_Q(s). Discrete summation can introduce a negative linear term even when the summand has nonnegative coefficients: the s⁴ term, for example, contributes −1/30 times its coefficient.",
    "compute": "Q has inner partition (h+1,h−1,…,1). Count its fillings by threshold-ideal DP at 0,…,|Q| and interpolate F_Q(s)=Σ_k q_k s^k over the rationals. Compute [t]F_{λ/μ}=Σ_k q_k B_k(1), with B₁(1)=1/2. The largest outer part is only 14, so each DP has at most 2¹⁴ ideal states.",
    "progress_signal": "There are two distinct certificates to check: a negative q_k disproves the conjecture for Q itself; a negative Bernoulli sum disproves it for λ/μ. In the latter case, verify the value independently by the signed strict-chain sum on the original endpoints."
  },
  {
    "idea": "Inflate different parts of the fixed skew shape (7,6,4,3,2)/(4,2) while holding the final width at 13. Assign block sizes q₁,…,q₇ by permuting (4,3,2,1,1,1,1), with exactly two enlarged blocks among indices 3,4,5. Put S_i=q₁+⋯+q_i and S₀=0. For each endpoint κ, replace row i by rows S_{i−1}<r≤S_i of length S_{i+κ_i−1}−r+1, for i up to the length of κ.",
    "why": "The seed has three minima, two maxima, and diagonal cells at indices 3,4,5. Inflation turns an off-diagonal cell into a rectangle but a diagonal cell into a triangle. Moving the same block sizes between these positions changes the relative sizes of competing branches, rather than simply lengthening an arm or deepening a symmetric cut.",
    "compute": "For the 72 assignments, label the D cells in row-major order. Compute A_j, the number of linear extensions with j descents, by appending available cells in a DP indexed by ideal, last cell, and descent count. There are at most 2¹³ ideals per shape. Sorting fillings by value and breaking ties by label gives F(t)=Σ_j A_j binom(t+D−1−j,D), hence D[t]F=Σ_j (−1)^j A_j/binom(D−1,j).",
    "progress_signal": "A hit requires the exact odd-j weighted sum to exceed the even-j sum. Report the block assignment, inflated endpoints, descent counts, and resulting rational coefficient. A close but positive difference is not a hit; the evidence so far favors positivity."
  }
]
