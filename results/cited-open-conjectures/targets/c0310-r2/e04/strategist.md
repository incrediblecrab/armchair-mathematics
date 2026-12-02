[
  {
    "idea": "Make the same polynomial factor occur in all seven entries of one odd permutation. Take I=(0,1,2,3,4,5,6) and J=(q−2,q−1,2q−5,2q−4,2q−3,4q−7,4q−6) for q=11,17,23,31.",
    "why": "Write C_n(t)=∏_{h=1}^n(h+(n+1−h)t). Reversing the three column blocks of lengths 2,3,2 gives five inversions, so the determinant subtracts C_{q−1}(t)^2 C_{2q−1}(t)^3 C_{4q−1}(t)^2. This is the unique permutation for which q divides every entry index plus one. Its product contains seven copies of C_{q−1}; every other product contains at most five. This singles out a negative term whose ordinary coefficient profile is worth comparing, without inferring a sign from its roots.",
    "compute": "Accumulate the even and odd permutation sums E(t), O(t) by subset DP over Z[t]: appending column j flips parity once per previously selected column greater than j. Inspect every coefficient of E−O through degree floor((16q−7)/2). As a control, increase only the last column by one; its residue then duplicates another column residue, destroying the sevenfold match.",
    "progress_signal": "Report (q,I,J,k,[t^k]E−[t^k]O) if the difference is negative. Otherwise compare the smallest exact interior ratio ([t^k]E−[t^k]O)/([t^k]E+[t^k]O) with its control to see whether the factor alignment actually increases cancellation."
  },
  {
    "idea": "Look inside the positive rank-six paired minor for a negative Littlewood–Richardson constituent, rather than enlarging the paired minor itself.",
    "why": "The tested rows (0,1,6,7,12,13) and columns (1,2,7,8,13,14) correspond to λ=(8,8,4,4,0,0) and μ=(9,9,5,5,1,1). Each ordinary coefficient of that minor is a positive-integer-weighted sum of constituent coefficients of the same degree. Its positivity does not settle their individual signs. For example, λ+μ gives columns (1,2,11,12,21,22) with multiplicity one, beyond the exhaustive column bound.",
    "compute": "For each of the 90 distinct rearrangements v of μ, sort λ+v in decreasing order to get ν. Deduplicate and retain ν with positive Littlewood–Richardson coefficient and ν₁+5>12. Use rows I=(0,…,5) and columns J=(ν₆,1+ν₅,…,5+ν₁). All determinants have degree 84, so one shared table of C_n(t) at integers t=0,…,84 suffices for exact determinant interpolation.",
    "progress_signal": "A negative [t^k] for any retained J certifies failure even though the parent coefficient is positive. If none occurs, report the number of distinct constituents excluded; this tests the individual minors, not the sign of a coefficient in another basis."
  },
  {
    "idea": "Test the bulk coefficients of large common shifts, where the normalized numerical matrix approaches rank one. Use (r,s)=(6,32),(10,32),(6,128) with I=(0,…,r−1) and J=(s,…,s+r−1).",
    "why": "At t=1, C_n(1)=(n+1)^n, so C_{s+i+j}(1)C_s(1)/(C_{s+i}(1)C_{s+j}(1)) tends to one for fixed i,j as s grows. Thus strong determinant cancellation persists at the specialization that sums all coefficients. The five tested edge coefficients do not constrain the sign in the bulk.",
    "compute": "Set D=r(s+r−1), N=s+2r−2. Evaluate the determinant modulo word-size primes on root-of-unity grids of length L>D, then invert the transform. Reconstruct signed coefficients by centered CRT until the modulus exceeds 2r!(N+1)^D: each permutation product has nonnegative coefficients summing to at most (N+1)^D. This recovers every individual coefficient exactly, with D at most 798.",
    "progress_signal": "Inspect every k from 6 to floor(D/2), retaining (I,J,k,c_k) for any negative integer. If all are nonnegative, symmetry closes the entire previously untested interior for these three shifts and strengthens the existing evidence for positivity without proving the conjecture."
  }
]
