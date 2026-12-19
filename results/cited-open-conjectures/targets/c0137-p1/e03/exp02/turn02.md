REPORT:

All **301 sums are square-free over \(\mathbb Q\)**. There were 43 odd squarefree \(m\le1001\) with at least three prime factors, and none had \(\varphi(m)=2^k\) for \(9\le k\le15\). The repeated-factor hypothesis is therefore ruled out on the entire requested grid.

For each pair, set \(N=2^k\), \(S=x^N+1+\Phi_m\), and \(H=NS-xS'\). Testing primes in increasing order and skipping those dividing \(N-\varphi(m)\), the first prime yielding \(\gcd(S\bmod H,H)=1\) was **3 for 221 pairs, 5 for 68, 7 for 8, and 11 for 4**. At the seed \((2N,m)=(1024,231)\), direct computation also gave \(\gcd(S,S')=1\) in \(\mathbb F_3[x]\).

These exclusions are exact: a repeated irreducible factor of the monic \(S\) could be taken monic in \(\mathbb Z[x]\), would divide both \(S\) and \(H\), and would retain its degree modulo the witness prime. No pair survived. This gives **no counterexample** to Nicol’s conjecture; it does not exclude a split into distinct non-cyclotomic factors.
