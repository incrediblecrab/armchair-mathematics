[
  {
    "idea": "Test a parity obstruction affecting several off-center splits at once: m=n=s=12t and d=5t for odd t in {41,43,45,47}.",
    "why": "On the subtracted side, both (t,4t) and (2t,3t) are pairs of rectangular RSK shapes' widths: all four widths divide s. On the positive side, s−1 and s+1 are odd, so every rectangular shape has odd width. Two such widths cannot sum to the odd degree d. Thus an entire identifiable class contributes only negatively, and there is no equal-width split.",
    "compute": "Let R_s have coefficient (f^λ)^2 at width k when k divides s and λ is the k-by-(s/k) rectangle, and zero otherwise. Compute its coefficients by the hook-length formula and set E=[x^d]R_s². One Gessel table through size 565 and width 234 suffices to compute the full D and the non-rectangle-pair remainder D+E for all four cases.",
    "progress_signal": "The exact witness condition is D+E<E, not merely E>0. If D is positive and already much larger than E, the synchronized rectangle losses are too small to explain a reversal at these parameters."
  },
  {
    "idea": "Test a growing-deficit diagonal: r in {96,128,192,256}, s=r²/c for c in {1,4,16}, and (m,n,d)=(s,s,2s−r).",
    "why": "The fixed-r ray results do not give uniform control when r grows. Here r²/s stays nonzero, so replacing falling factorials by powers in the stable counts can incur order-one relative corrections, while the two diagonal products still agree to leading order.",
    "compute": "Using the stable b formula, sum D=Σ_{a=0}^r (b_a(s−1)b_{r−a}(s+1)−b_a(s)b_{r−a}(s)) exactly. Every split is stable since s−1≥2r. Only deficits through 256 are needed, even at s=65536.",
    "progress_signal": "Compare the exact ratios s²D/(rB) at fixed c, rather than raw D/B: the former has fixed-r leading value 1, whereas the latter shrinks even without a sign change. Only a negative integer D certifies a counterexample."
  },
  {
    "idea": "Test whether the aggregate contribution from widths above 96 can overwhelm the certified core. Take u=m−1 in {256,320,384}, v=n in {u+1,u+33,u+97}, and 156≤d≤190.",
    "why": "Every split has a reflected partner, and every split outside the certified core has exactly one width above 96. This isolates a collective failure that neither an unreflected-boundary test nor a single negative-split test measures. The existing evidence favors the conjecture; this search can also certify when the entire fringe is too small to matter.",
    "compute": "Sum the terms p(u,i)p(v,j)(h_v(j)−h_u(i)) with i+j=d and both widths ≤96 to get the exact core C. Set A_s(j)=min(s!−U_s(96), binom(s,j)²(s−j)!), an upper bound on p(s,j) by counting marked increasing subsequences. For each fringe pair i<97≤j, bound its possible loss by A_v(j)p(u,i)max(0,h_u(i)−j)+A_u(j)p(v,i)max(0,2u−1−h_v(i)). Sum these bounds to get L.",
    "progress_signal": "C≥L rules out the triple exactly. For every survivor compute the full integer D using the same Gessel table as in the parity test. A negative fringe matters only if its magnitude exceeds C."
  }
]
