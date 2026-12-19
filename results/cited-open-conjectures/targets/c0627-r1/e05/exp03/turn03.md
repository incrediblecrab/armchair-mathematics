REPORT:

No counterexample. At \(q=16,\ r=k=5\), every one of the \(16^5=1{,}048{,}576\) labeled five-cycles and all \(16^6\cdot2\cdot16=536{,}870{,}912\) joined-triangle parameter choices have an 80-term zero sum. Both families have the conjectured threshold length \(155\). This rules them out, not a counterexample elsewhere.

**Five-cycle.** Full link transfer found zero misses at both lengths 49 and 80. For each selection \((a,b,m)\) from \((u,v,u+v)\), the transfer retained length \(a+b+m\) and endpoint contributions \((n,sn+b+m)\bmod16\), where \(n=a+b+2m\). For the word \(s=(1,15,15,1,15)\), the exact indexed count is \(N_{80}=187556632332122250132907232670282352275\). An explicit profile in cyclic link order is
\[
((0,0,0),(0,14,1),(2,13,1),(5,14,0),(15,14,1)).
\]
It selects 80 terms, uses 30 of the 31 terms on the fifth link, and has ordinary coordinate sum \((480,16,272,288,64)\), zero modulo 16.

**Joined triangles.** A single split rejects every translation. Enumerating all \(16^3\) words on each side with binomial weights, subject to both private sums being zero, gave the exact minima
\[
\min_L F_L(32,0)=82{,}402{,}525{,}513{,}925,\qquad
\min_R F_R(48,0)=17{,}892{,}495{,}848{,}130.
\]
Thus every pair admits 32 left terms and 48 right terms, each with original shared height zero. The transformed shared sum is \(0+d\cdot0+48z\equiv0\pmod{16}\), so no \(z\) survives for either \(d=4\) or \(8\). In fact, on each side every word attained all 16 heights at every length from 23 through 54.
