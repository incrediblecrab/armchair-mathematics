[
  {
    "idea": "Test odd degrees deep in the diagonal right tail: m=n=s, 48≤s≤56, with odd t between s and 3s/2.",
    "why": "The evidence favors the conjecture, but the observed decline in the shifted-to-unshifted ratio leaves this band open. Odd t rules out the known negative equal-width summand. The question is whether several unequal-width pairs can lose more than the remaining pairs gain.",
    "compute": "Build exact RSK rows through size 57 by the single-box removal recurrence. For each (s,t), pair splits (a,t−a) and (t−a,a), then sum every pair to obtain A=[x^t]P_{s−1}P_{s+1} and B=[x^t]P_s².",
    "progress_signal": "Rank by the exact ratio A/B and record how many mirrored pairs have negative combined contribution at the minimum. Only (s,s,t,A,B) with A<B is a counterexample."
  },
  {
    "idea": "Test lower-tail degrees where two different unequal-width splits exchange dominance as the block-size ratio varies.",
    "why": "Take b=a+3 and t=a+b. The fixed-width growth factors a^(2m)b^(2n) predict a crossover between (a,b) and (a+1,b−1) near n/m=log((a+1)/a)/log(b/(b−1)). Transferring one element favors these splits by different amounts. Exact counts can test the crossover without trusting its asymptotic location.",
    "compute": "Use integer-scaled Gessel coefficients through width 22 and size 161. For 4≤a≤10, 60≤m≤96 and m+9≤n≤160, compare P_{m,a}P_{n,b} with P_{m,a+1}P_{n,b−1}. Locate exact order reversals as n increases, check whether these are actually the two largest splits, and compute the full D on both sides of each reversal.",
    "progress_signal": "The relevant signal is a dip in the full D/B at a verified dominant-split switch, where B=[x^t]P_mP_n. Report both integer product coefficients for any negative D; a switch alone is not evidence against the conjecture."
  },
  {
    "idea": "Test highly unequal blocks where the short permutation switches between being increasing and having LIS one below its maximum.",
    "why": "Write H(s,j)=P_{s,s−j} and t=m+n−d. In the unshifted product, the short-block deficit-zero and deficit-one weights are T0=H(n,d) and T1=(m−1)²H(n,d−1). Near T0=T1, the transfer reduces the short block's deficit-one multiplicity to (m−2)² while that layer still matters. Choosing m<d puts this crossover outside the certified fixed-deficit range.",
    "compute": "For 20≤d≤32, take m=floor(d/2) and floor(3d/4), and scan 2d≤n≤d+2m ceil(sqrt(d)). Tabulate long-side H by squared hook lengths over shapes (n−j,μ), μ a partition of j; use degree-2j interpolation from sizes 2j through 4j for repeated evaluations. Use exact short rows and sum every deficit split for both products.",
    "progress_signal": "At each exact T0−T1 sign change, record (T0+T1)/B to check whether the two layers carry most of the coefficient. Compare the minimum full D/B there with the minimum over the scan; retain (m,n,t,B+D,B) if D<0."
  }
]
