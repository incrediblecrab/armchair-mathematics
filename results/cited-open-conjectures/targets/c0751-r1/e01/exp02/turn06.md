REPORT:
Every positive height vector in the proposed \(p=47\) family has a direction \(u\) with **\(m_S(u)=47\)**. The secant screen also excluded all 83 tested primes \(p\equiv15\pmod{16}\) from 47 through 4943. No height vector reached the triple-plane test. This rules out the hypothesis over the tested range, not a counterexample elsewhere to Question 1.1.

**Exact certificate for \(p=47\).** Let \(A=\{x^2\bmod 47:0\le x<47\}\), in increasing order. Give indices \(24,25,42\) weight \(w_i=2\) and all others weight 1. In the order of \(A\), assign the following witness neighbor \(j(i)\) to each index:
\[
(1,0,1,4,3,7,6,9,8,16,16,17,16,21,18,25,24,28,27,34,37,34,34,2).
\]
For each witness chord \(\{i,j(i)\}\), compare it with every *other* unordered chord \(\{v,z\}\subset A\) satisfying \(v+z\equiv i+j(i)\pmod{47}\). These are exactly its parallel competitors. Let \(k,r\) be the respective circular index gaps, each between 1 and 23. The exact maximum over all these comparisons was
\[
\max\frac{(w_v+w_z)\,6627k}{w_i\,r(6627-5r^2)}
=\frac{59643}{66242}<1.
\]

To see why this excludes **arbitrary positive real heights**, write \(L_k=2\sin(\pi k/47)\). The inequalities \(\sin x\le x\), \(\sin x\ge x-x^3/6\), and \(\pi^2<10\) give \(L_k/L_r\le 6627k/[r(6627-5r^2)]\). Choose \(i\) maximizing \(h_i/w_i\). The certificate then gives, for every competitor,
\[
\frac{h_v+h_z}{L_r}<\frac{h_i}{L_k}<\frac{h_i+h_{j(i)}}{L_k}.
\]
Orient the parallel base chords consistently. The rightmost slope occurs on exactly one spatial secant: the lift from the lower endpoint to the upper endpoint of the witness chord. A generic normal perpendicular to that secant therefore makes exactly one pair of dot products coincide, leaving **47 distinct values among 48 sites**.

Across the 83 primes, the same necessary condition—that a class cannot have a unique largest sum-slope—excluded 3 primes in two bound-propagation rounds, 19 in three, 34 in four, 25 in five, and 2 in six. None remained unresolved in that range.
