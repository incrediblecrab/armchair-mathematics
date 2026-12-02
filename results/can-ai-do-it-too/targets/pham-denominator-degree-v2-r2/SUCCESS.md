Verifier confirmed a counterexample.

CONSTRUCTION:
Use the cyclic concatenation P=(CD)^2(DC)^2 with C=WBB and D=WWBB; no complementation or reversal. It has 28 beads and eight white runs of least period eight.

VERIFIER:
VERDICT:
{
  "refutes": true,
  "reason": "P=(CD)^2(DC)^2, with C=WBB and D=WWBB, has 28 distinct rotations. Its limiting series has reduced denominator degree 21, not 28. The cancellation follows from an exact reverse-history identity, not a fit to finitely many levels.",
  "certificate": "Write b_i=1 for B and 0 for W. Original row i of the recurrent partition has size 28k-v, where v=i-b_i. After choosing coordinate u in a reverse move, the next original coordinate v is legal iff v<=u+2: the chosen size becomes the new partition length, and surviving rows gain one. Equal coordinates are one choice. At fixed depth, newly created rows are too short to play for all sufficiently large k.\n\nLet U count nonempty reverse histories from a phase. Cut just after the next BB run, with last coordinate a. The first right coordinate is a+2, and every other left coordinate is at most a-1. Thus a nonempty right history can be inserted only immediately after playing a; once play returns left, it cannot cross right again. Consequently U=f+e*U_next, where f counts nonempty left-only histories and e counts those containing a. Exact enumeration gives (f_C,e_C)=(x+2x^2+2x^3,x^2+2x^3) and (f_D,e_D)=(x+2x^2+3x^3+3x^4,x^2+2x^3+3x^4).\n\nPut T=e_C*e_D=x^4(1+2x)(1+2x+3x^2), A=f_C+e_C*f_D and B=f_D+e_D*f_C. At phase zero the four successive pairs are CD,CD,DC,DC, so (1-T^4)U=A+T*A+T^2*B+T^3*B=(1+T)(A+T^2*B). Every other phase reaches phase zero by finitely many polynomial transfers, including an initial partial block if needed. Hence Q=(1-T)(1+T^2) clears every phase denominator.\n\nSumming gives H=(1-x)Σ_s(1+U_s), since histories of length d from all roots count each vertex of level at most d once, by its unique forward path. The resulting QH has ascending coefficients [28,12,24,40,41,-12,-87,-84,61,247,988,2552,4664,6645,7968,7667,3603,-5182,-13257,-13486,-5944,1112,2112,288]. Its polynomial gcd with Q is 1, so degree(Q)=21 is exact."
}

