REPORT:
**No counterexample exists at \(n=8266\) or \(n=8267\): the exact search gives \(\Delta(8266)\le3\) and \(\Delta(8267)\le3\).** The only normalization was \(F(0)=0\), by complementation. Neither reflection symmetry nor constant ends were assumed.

On both rows, only the all-zero assignment on the exposed ends survived through prime 8147. At 4129, exactly one of the 64 central completions passed all four \(W_s\) residues. At 4127, one of 16 flank extensions passed; at 4111, one of \(2^{32}\) passed. Each survivor was all zero on the assigned bits. Later primes admitted nonzero partial assignments, each of which was tested with its originating assignment intact.

| \(n\) | Survivors at \(3889\to7759\to7757\) | Survivors at 3137 | Constant-block branches | Other branches passing 3121 |
|---:|---:|---:|---:|---:|
| 8266 | \(1339\to2\to1\) | 93 | 1 | 0 of 92 |
| 8267 | \(1220\to1\to1\) | 49 | 1 | 0 of 48 |

The sole constant-block branch on each row was zero throughout \([3137,n-3137]\). On the odd prefix of order \(N\), the exact upper bounds on the fraction of the leading endpoint contribution that the tail could cancel were
\[
B(8265,3136)=\frac{33102145066122720}{33839849734193593}<1,\qquad
B(8267,3136)=\frac{59266849756240}{60639679908873}<1.
\]
Thus any remaining one on the prefix would contradict the required integer equalities \(M_0=M_1=0\). For \(n=8266\), the degree bound also forces the omitted endpoint to zero: a polynomial of degree at most \(8262\) vanishing on all \(8266\) prefix points is identically zero.

The counterexample hypothesis is ruled out on these two rows. This supports the conjecture locally, not for all \(n\).
