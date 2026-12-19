{
  "action": "deepen",
  "reason": "Test the entire five-odd-multiplicity stratum in C₃⁷. The 12-pair kernels are already classified, and an exact pair-sum test can find or exclude the four remaining singleton labels without enumerating quadruples.",
  "hypothesis": {
    "idea": "Twelve pairs and five distinct singletons may give a 29-term sequence avoiding length 15. This would refute the conjecture at k=5, since D(C₃⁷)=15.",
    "why": "Translate one singleton to zero. Write Rᵢ for the sums attainable with i paired terms and Pⱼ={s : −s∉R₁₄₋ⱼ∪R₁₅₋ⱼ}. Avoidance is equivalent to every j-subset of the four nonzero singletons having sum in Pⱼ: the two forbidden layers account for taking or omitting the zero singleton.",
    "compute": "Use the 637 rank-seven kernels and the rank-six kernels obtained by deleting a zero coordinate from the 21 non-full-support parents. For distinct a,b∈P₁∖{0} with t=a+b∈P₂, form C=(P₁∩(P₂−a)∩(P₂−b)∩(P₃−t))∖{0,a,b} and Q=P₂∩(P₃−a)∩(P₃−b)∩(P₄−t). A completion exists exactly when some q∈Q has |C∩(q−C)|>𝟙[−q∈C]; the subtraction excludes the unique diagonal x=y=−q. In rank six, test all-inside choices in the pair span separately; otherwise an automorphism fixing that span pointwise normalizes one outside singleton to e₇. For any hit, output the 29 terms and independently verify F(15,0)=0 by indexed recurrence."
  }
}
