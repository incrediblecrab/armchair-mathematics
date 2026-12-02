[
  {
    "idea": "The conjecture as stated is false already for λ=(3,1) and the column μ=(1,1,1,1).",
    "why": "The only required gap is 3−1=2. There is no condition comparing the last positive part to zero, and no length restriction on μ.",
    "compute": "Example 6.3 gives b_{λ,μ}(q,u)=(q−u)(q²−u)(1+q+q²+u). Set q=0 and u=−t: since P_μ(0)=s_μ, this gives the requested Schur coefficient.",
    "progress_signal": "Exact certificate: [s_(1,1,1,1)]P_(3,1)(−t)=t²−t³. The coefficient of t³ is −1."
  },
  {
    "idea": "A negative lowest-degree term occurs with neither shape a hook: λ=(5,3,1), μ=(2,2,1^5).",
    "why": "Both source gaps are 2. The Pieri rule (6.5) gives P_(5,3,1)=e₁P_(5,3)−P_(6,3)−P_(5,4), so cancellation can be tested at a noncolumn target even though its coefficient is nonnegative at t=1.",
    "compute": "Invert only the dominance interval [μ,λ] using (1.6). Start with c_λ=1 and visit ρ in decreasing dominance order, setting c_ρ=−Σ_{ρ<ν≤λ} c_ν K_{ν,ρ}(−t). Compute each K by the charge sum in §2.10; there are only 30 partitions of size 9 in total.",
    "progress_signal": "Exact certificate: c_μ=t⁷−t⁶. Here the lowest nonzero coefficient is −1, and evaluation at t=1 hides it."
  },
  {
    "idea": "Even the weaker monomial positivity fails with both gaps equal to 3: take λ=(8,5,2) and content μ=(2,1^13).",
    "why": "A negative monomial coefficient rules out Schur positivity because ordinary Kostka numbers are nonnegative. This test uses neither a minimal gap nor a last part of 1.",
    "compute": "In (2.21)–(2.23), the two 1s occupy the first two boxes of row 1, switching off the factor at (1,1). The other 11 horizontal factors have degree bounds 1+leg(x) summing to 18. Exactly one tableau attains all bounds: (2,2) must exceed the bottom of column 1, and the top of each column from column 3 onward must exceed the bottom of the preceding column. Thus the entries 2 through 14 fill the remaining boxes in column order.",
    "progress_signal": "Exact certificate: [t^18 m_(2,1^13)]P_(8,5,2)(−t)=(−1)^(18+11)=−1, the leading sign of the unique maximal-degree tableau."
  }
]
