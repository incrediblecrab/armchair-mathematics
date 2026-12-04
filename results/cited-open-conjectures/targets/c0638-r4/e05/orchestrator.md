{
  "action": "synth",
  "reason": "The evidence favors Chen's conjecture. At n=1024 and 2048 the right tail is certified, but the indices below 2√n remain unchecked. Exact cumulative counts can complete both rows and distinguish a genuine loss of curvature from a weak occupation bound.",
  "hypothesis": {
    "idea": "Near k=2√n, test whether conditioning an occupied site to be the highest occupied site strengthens log-concavity.",
    "why": "Write H_k=P_k/A_k and R(x)_k=x_k²/(x_(k-1)x_(k+1)). Then R(P)_k=R(A)_k R(H)_k exactly. The previous union bound controls the size of 1-H_k, not its curvature. If R(H)_k<1, the exact product measures whether the correction can actually reverse the inequality.",
    "compute": "For n=1024 and 2048, set q=ceil(2√n). Reconstruct C_0 through C_(q+1) by the logged Toda/CRT recurrence with prime product exceeding n!, difference to obtain P, and test D at every 2≤k≤q. Together with the certified tail this completes both rows. For q-ceil(n^(1/6))≤k≤q, compute the two factors by exact cross-multiplication, using A_j=sum over m=j,…,n of (-1)^(m-j) binom(n,m)^2 (n-m)! binom(2m-1,m-j), from the diagonal Bessel expansion. Report a counterexample only with the three actual P counts and their negative D."
  }
}
