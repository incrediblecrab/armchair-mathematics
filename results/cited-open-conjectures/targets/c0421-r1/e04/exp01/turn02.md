REPORT:

The 16-probe hypothesis holds for **all 12,250 odd primes \(p\le131072\)**. In fact, 14 probes suffice, and 13 do not. This verifies Conjecture 1.7 throughout the tested range; it does not settle the conjecture for larger primes.

The unique prime requiring 14 probes was \(p=71363\). Its first surviving nonresidue was \(c=32\), with exact certificate
\[
32^{35681}\equiv-1\pmod{71363},\qquad
\prod_{r=0}^{35681}Q_r(32)\equiv875\pmod{71363}.
\]
The 13 preceding nonresidues each failed. Their \((c,\text{first vanishing row})\) pairs were
`(2,16650), (5,13033), (6,11653), (8,17020), (13,1034), (14,25248), (15,17748), (17,20986), (18,27139), (20,7156), (22,24089), (24,32934), (31,11591)`.
These values can be rebuilt from \(q_0=q_1=1\) and \((r+1)q_{r+1}=(2r+1)c^{r\bmod2}q_r-rq_{r-1}\pmod p\).

Across the full scan, **8,700 primes had a survivor within two probes**. In the priority class \(p\equiv3\pmod8\) above 8192, the first probe alone succeeded for 1,713 of 2,836 primes. The largest value of a least surviving nonresidue was \(61\), at \(p=35279\).
