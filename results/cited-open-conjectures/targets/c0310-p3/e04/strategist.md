[
  {
    "idea": "Test three simultaneous distant-column exchanges at rank 9. A failure could come from their interaction rather than from any one distant column.",
    "why": "The determinant for three exchanges involves six signed products of single-exchange minors. Even coefficientwise positivity of all the single-exchange minors does not determine the sign after subtraction.",
    "compute": "Write c_n(t)=∏_{h=1}^n(h+(n+1−h)t). Fix I=B={0,…,8} and write D_J=det[c_{i+j}(t)] with indices increasing. For W={12,19,29,42,58}, compute D_B and the 45 polynomials T_pq=D_{(B minus {p}) ∪ {q}}. For every triple P⊂B and Q⊂W, recover D_{(B minus P) ∪ Q}=det(T[P,Q])/D_B² by exact polynomial division. Use decreasing order for P and increasing order for Q in this identity.",
    "progress_signal": "A negative coefficient in the quotient gives explicit J, k and [t^k]D_J; verify it directly from the product formula. Otherwise this rules out all 840 three-exchange minors in the family."
  },
  {
    "idea": "Look for a negative coefficient at k of order 5 log s when five columns have a very large common shift s but their gaps grow on the smaller scale √s.",
    "why": "At t=1/s, the fraction of a linear factor's value contributed by its t term is (n+1−h)/(sh+n+1−h). For n=s+O(√s), these fractions sum to roughly log s. Thus five-entry permutation products put substantial weight in a band that is neither a fixed distance from the edge nor a fixed fraction of the degree. This locates a test band without assuming the determinant itself has positive coefficients.",
    "compute": "Take L=24,32,48, s=L², I=(0,1,2,3,4), J=(s,s+1,s+L,s+L+2,s+2L+3), and K=10 ceil(log₂ s). Compute the determinant modulo t^(K+1) by signed subset expansion. To build all entries with one recurrence, tabulate E_0(u)=1, E_n(u)=(n+u)E_{n−1}(u) modulo u^(K+1), then use c_n(t)=(1−t)^n E_n((n+1)t/(1−t)).",
    "progress_signal": "Record the exact smallest ratio [t^k]D / [t^k]∏_i c_{i+j_i}(t) over 9≤k≤K, pairing rows and columns in increasing order. A negative ratio identifies the coefficient to certify; positive results exclude only the computed band and its reflection."
  },
  {
    "idea": "Test each possible missing column on a grid with unequal row and column strides, using one determinant pencil to separate the gap positions exactly.",
    "why": "With strides p≠q, the two alternants in the moment formula have different exponent lists, unlike a principal grid. The pencil tests sparse minors on both axes without averaging different gap positions into one coefficient.",
    "compute": "Take r=9,12 and (p,q)=(2,5),(3,4). Put H_ij=c_{pi+qj}(t) for 0≤i<r, 0≤j≤r. In det[H_ij+zH_{i,j+1}]_{0≤i,j<r}, the coefficient of z^ℓ is exactly the minor omitting column r−ℓ: only a suffix of ℓ columns can shift without duplicating a column. Compute all r+1 maximal minors by one cofactor-vector calculation per integer t, then interpolate through degree (p+q)r(r−1)/2+qr.",
    "progress_signal": "A negative [t^k z^ℓ] directly specifies I=(0,p,…,(r−1)p), J={0,q,…,rq} minus {q(r−ℓ)}, and the offending monomial. If all are nonnegative, every gap position on these four grids is excluded. The existing evidence favors the conjecture, but does not prove it."
  }
]
