{
  "action": "deepen",
  "reason": "Target fixed degree rather than fixed deficit or fixed m. An exact moment bound could settle degrees 4–10 for every m,n, including arbitrarily large near-diagonal pairs that the insertion cutoff does not reach.",
  "hypothesis": {
    "idea": "For each fixed LIS length k, certify a threshold beyond which p(s,k)=P_{s,k} is log-convex in s. Once both indices are in the certified tail, this implies the desired inequality at degree d: for i+j=d and S=m+n, the sequence p(t,i)p(S−t,j)+p(t,j)p(S−t,i) is symmetric and log-convex, hence decreases toward the center. Pairing splits is essential; an individual split can be negative.",
    "why": "Write C(s,k)=sum_{i≤k}p(s,i). By Schur orthogonality, C(s,k) is the s-th moment of X=|Tr U(k)|² for Haar U(k), with 0≤X≤k². Thus H_s=C(s−1,k)C(s+1,k)−C(s,k)² is itself a moment sequence: H_s=E[(XY)^(s−1)(X−Y)²]/2 for independent copies X,Y. The Hankel determinant for p(s,k)=C(s,k)−C(s,k−1) is at least H_s−B_s, where B_s=C(s−1,k)C(s+1,k−1)+C(s−1,k−1)C(s+1,k). Since B_{s+1}≤R B_s for R=k²(k−1)², the two exact checks H_s≥B_s and H_{s+1}≥R H_s certify the entire tail by log-convexity of H.",
    "compute": "Find those thresholds for k=2,…,9 using exact cumulative rows; k=1 is constant. For each d=4,…,10 let T start the common certified tail and K=d−1. For the strip 2≤m≤T, use D≥C(n+1,K)−C(n,K)−L_n, where L_n=C(n+1,K−1)+sum_{i=2}^{d−1}p(T,i)C(n,d−i); prepending the maximum gives p(T,i)≥p(m,i). Find N where C(N+1,K)−C(N,K)≥L_N and C(N+1,K)/C(N,K)≥(K−1)². These checks propagate because the C ratio is nondecreasing while L grows by at most (K−1)² per step. Check the remaining finite strip by exact convolution. Only a negative D, not a failed threshold check, is a candidate."
  }
}
