[
  {
    "idea": "Stretch an interior row between two fixed pieces. Test λ=(m+9+a,m+7,m+5,3+b,2,1), μ=(m+5,m+4,2), with a,b∈{0,1,2} and every integer m≥b+1.",
    "why": "Unlike lengthening an outer arm, this separates two sets of required column comparisons without deleting either. The sign of the slope for all m reduces to the sign of a polynomial of degree at most 17, so a late crossing can be found or excluded exactly.",
    "compute": "Write Ω_m(t)=|ShPP_{λ/μ}(t−1)|. Row 3 is a chain of length h=m+3, with r=13+a+b cells outside it. Order reciprocity gives roots 0,−1,…,1−h, so Q_m(t)=Ω_m(t)/binom(t+h−1,h) has degree at most r and Q_m(0)=hΩ′_m(0). Compute Q_m(0) by interpolation at k=1,…,r+1. For entries x≤y at columns 6+b and m+6 of row 3, the intervening cells contribute binom(m−b−1+y−x,y−x). Thus Ω_m(k) has degree at most k−1 in m. Clearing the common denominator shows N(m)=(m+4)_r Q_m(0) has degree at most r, where (z)_r is the rising factorial.",
    "progress_signal": "Recover N from r+1 exact parameter values and isolate its real roots. An integer m in a negative interval gives the certificate [t]Ω_m=N(m)/(h(m+4)_r)<0. If no such integer exists, the negative-slope hypothesis is ruled out for all nine infinite families, not just for sampled lengths."
  },
  {
    "idea": "Test shapes with one minimum and many maxima: μ=(s,s−1,…,1), s∈{2,3,4}, and λ_i=2(p−i)+3+ε_i for i=1,…,p, with p∈{6,7} and ε∈{0,1}^p.",
    "why": "Fixing the unique minimum at (1,s+1) turns the count into a sum of the order polynomial of the remaining shape. Such summation need not preserve positivity: the linear coefficient of Σ_{q=1}^t q⁴ is −1/30. The uneven outer corners test this mechanism on legal shifted shapes; the power sum itself is not a candidate.",
    "compute": "Let R be the shape after removing the minimum, equivalently increasing μ₁ by one. Then Ω(t)=Σ_{q=1}^t Ω_R(q). For each s, share one strict-diagram chain DP across outer endpoints; none has λ₁>16. If C_j(R)=Δ^jΩ_R(0), summing the binomial basis gives [t]Ω=Σ_{j≥1}(−1)^{j−1}C_j(R)/(j(j+1)).",
    "progress_signal": "Look for Ω_R with nonnegative coefficients but a negative displayed sum: that isolates summation as the cause. Save λ, μ and the C_j(R) vector, then verify the slope from direct filling counts of the original shape. A negative coefficient already in Ω_R would instead certify R itself."
  },
  {
    "idea": "Repeat small rectangular panels while keeping chain length bounded. For k=3,…,6 and w∈{3,4}, give rows 2j+1 and 2j+2 the same column interval [b_j,b_j+w−1], where b_j=2k+2+(k−1−j)(w−2), 0≤j<k. Append shifted rows of lengths 3,2,1 starting on the diagonal.",
    "why": "Every join retains two column inequalities, and every panel contains a 2×2 square, so the ribbon run-order cancellation does not apply. Adding panels increases area without producing a long chain: a weakly southeast path can visit at most three panels. This tests repeated joins rather than weakening a single one.",
    "compute": "For a panel row i with interval [l,u], take λ_i=u−i+1 and μ_i=l−i; the tail has μ_i=0. Count fillings by transferring weakly increasing row tuples and enforcing inequalities on shared columns. With d=2kw+6, weak and strict counts at t=1,…,d/2 give Ω(t) and Ω(−t) by reciprocity; add Ω(0)=0 and interpolate exactly. The largest alphabet is 27 and row width is at most four.",
    "progress_signal": "Use a matched ordinary-skew control: start all three tail rows at column 2k+1 instead, keeping their lengths. This preserves area and every panel join. A negative coefficient in the shifted polynomial, verified from its integer counts, is decisive; a smaller positive slope than the control is not. Existing evidence still favors positivity."
  }
]
