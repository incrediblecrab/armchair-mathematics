[
  {
    "idea": "At k=2, search just inside the support boundary: take mu=(N,3,2) for N=9,13,17 and lambda dominated by mu with at most four rows and 2*lambda_1-N equal to 1 or 3.",
    "why": "The Schur coefficient vanishes when 2*lambda_1<N. Just inside that boundary, few Littlewood–Richardson terms survive, but the orthogonality equations still subtract contributions. The long first row makes this test inexpensive even at size 22.",
    "compute": "Let T be the partitions dominating mu. Form B[a,b]=sum_{u,v} q^|v| LR(u,v;a) LR(u,v;b), restricting u,v to subshapes of both a and b. This is [s_a]s_b[X+qX]; by (2.1), these plethystic Schurs are dual to ordinary Schurs at t=q^2. Thus P_mu is a combination of them indexed by T. Solve B[T,T]w=unit(mu) modulo q^65; B(0) is the identity. The desired coefficient through degree 64 is B[lambda,T]w times the product over cells of [arm+2*(leg+1)]_q.",
    "progress_signal": "Record (N,lambda,d) and the exact negative integer at q^d, if found. As a boundary control, the same computation must give zero for 2*lambda_1<N: a contributing LR pair would require N<=u_1+v_1<=2*lambda_1."
  },
  {
    "idea": "Test arbitrarily large k at the start of each new t-degree band for mu=(3,3,2) and (4,3,2), rather than sampling a few large integers.",
    "why": "At degree d=j*k+r, the signed t^j layer of J_mu starts contributing before all of its terms are present. For fixed small r the normalized coefficient is exactly a polynomial in k, so a sign change beyond a finite sweep is detectable.",
    "compute": "Compute b[i,h]=[q^i t^h s_lambda]J_mu for every lambda using the fixed-content fillings in (2.3), then (2.4) with p_m mapped to (1-t^m)p_m. Let n=|mu| and U=sum_i binom(mu_i,2), the q-degree bound from maj in (2.5). For every occurring band j and 0<=r<=U, sum b[i,h]*binom(n-1+j*k+r-i-h*k,n-1) over i+h*k<=j*k+r. For k>U the summation set is fixed, so the result has degree at most n-1 in k. Use exact real-root isolation to test the integer sign intervals.",
    "progress_signal": "A negative interval counts only if it contains an integer k>U. Report that k, lambda, d=j*k+r, and the evaluated binomial sum. Otherwise the tested band starts are cleared for every k>U, not just the interpolation points."
  },
  {
    "idea": "Look for a sign obstruction near q=1 for mu=(3,3,2,2,1,1) and (4,3,3,2,1), with k=3,4,5. Test moments of each Schur coefficient, not just its value at q=1.",
    "why": "A positive value at q=1 can hide negative coefficients. If F(q)=sum_d a_d*q^d has nonnegative coefficients, its moments m_j=sum_d a_d*d^j must make the matrix H=(m_{i+j}) for 0<=i,j<=2 positive semidefinite.",
    "compute": "Put q=exp(z), t=exp(k*z). Build the Schur Gram matrix from (2.1) using symmetric-group characters, cancelling the common zero in each power-sum ratio before truncating modulo z^5. Solve for P_mu=s_mu+sum_{eta<mu} u_eta*s_eta by orthogonality to each s_eta below mu. The constant Gram matrix is positive definite, so one rational factorization suffices for all five orders. Multiply by the cell product of [arm+k*(leg+1)]_q from (1.1). For each resulting Schur coefficient F, take m_j=j!*[z^j]F(exp(z)).",
    "progress_signal": "A negative principal minor of H is an exact certificate: report mu, lambda, k, the moments, and the minor. A zero m_0 with any nonzero higher moment also certifies failure. Passing these tests is necessary evidence only, not a proof of positivity."
  }
]
