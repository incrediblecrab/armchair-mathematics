[
  {
    "idea": "Test whether two adjacent column comparisons can jointly make the linear coefficient negative. Take λ=(b+9,b+7,b+5,6,5,3,2,1), μ=(7+u,6,5), with b∈{4,6,8} and u∈{1,2,3}. Rows 3 and 4 overlap in exactly columns 8 and 9.",
    "why": "Cutting between those rows separates an ordinary skew block from a shifted block. Unlike the one-column interface, this gives two nonredundant inequalities: a filling can violate either one without violating the other. The one-column tests do not measure their interaction.",
    "compute": "For each of the nine shapes and each S⊆{8,9}, keep both blocks' internal comparisons and impose only the cross-row comparisons in S. On the resulting ideal lattice count C_j, the chains of j proper inclusions from bottom to top. Compute L_S=Σ_j(−1)^(j−1)C_j/j exactly. The disconnected control has L_∅=0; only S={8,9} gives the requested shape.",
    "progress_signal": "Record I=L_{8,9}−L_8−L_9. With both single-comparison slopes positive, I<−(L_8+L_9) certifies a counterexample; I<0 alone does not. Retain the full chain vector for any crossing."
  },
  {
    "idea": "Test unequal enlargement of diagonal and off-diagonal cells in the seed S=SD_(7,6,4,3,1)∖SD_(4,2). Split [14] into seven consecutive blocks, initially all of size 2. Transfer one unit between a block in {3,4,5} and one in {1,2,6,7}, in either direction.",
    "why": "If p(i) is the block containing i, the enlarged shape consists of i≤j with (p(i),p(j))∈S. This preserves strict skew diagrams: each boundary is the inverse image of an ideal. A retained diagonal cell becomes a triangle, while an off-diagonal cell becomes a rectangle. The transfer changes both types of cell without changing the bounding staircase or merely extending an arm.",
    "compute": "Test the uniform control and all 24 directed transfers. Label cells in row-major order. Use an ideal DP that tracks the last row appended and the descent count to obtain A_k, the number of linear extensions with k descents. For d cells, set E=Σ_{k even} A_k/binom(d−1,k) and O=Σ_{k odd} A_k/binom(d−1,k). The exact linear coefficient is (E−O)/d.",
    "progress_signal": "Compare O/E for each transfer with its reverse and the uniform control. O/E>1 is the sign crossing, not merely a smaller positive slope. For a crossing, recover λ and μ from the two enlarged boundaries and independently verify (E−O)/d by proper-chain counts."
  },
  {
    "idea": "Look for a negative value at a positive dyadic argument in nine fixed-area shapes: λ=(16,14,11+a,10−a,7,5,3,1), μ=(11,9,6+b,4−b), a,b∈{0,1,2}. Every interval contains the 64 middle diagrams η+ε, where η=(13,11,8,6,4,2) and ε∈{0,1}⁶.",
    "why": "The six independently movable corners give many intermediate diagrams contributing to the identity Ω_{λ/μ}(2x)=2Ω_{λ/μ}(x)+Σ_{μ<ν<λ}Ω_{ν/μ}(x)Ω_{λ/ν}(x). At x=1/2 the left side is exactly 1. If the full middle sum exceeds that budget, the polynomial is negative at a positive argument, which directly refutes coefficientwise positivity.",
    "compute": "For each 37-cell shape, run proper-chain DP once from μ and once backward from λ. Evaluate every required interval polynomial as Σ_j C_j binom(x,j) at x=1/2,1/4,1/8. Tabulate the contribution of the 64 specified diagrams separately, but use every strict intermediate ν in the sign test.",
    "progress_signal": "A full middle sum greater than Ω_{λ/μ}(2x) gives an explicit witness (a,b,x); certify it with the endpoint chain vector and the exact negative rational Σ_j C_j binom(x,j). The 64-term subtotal alone is not a certificate. No crossing would leave the existing evidence favoring positivity, without proving it."
  }
]
