REPORT:
**No counterexample exists for \(n=8252,8253,8254,8255\).** The exact computation excludes every nonconstant Boolean profile of deficit at least four on these rows, without assuming reflection symmetry or sparsity. This supports the conjecture at these four sizes, not for all \(n\).

After normalizing \(F(0)=0\), the order-8252 identity tied all five bits at each available shift. The order-8254 identity also tied the triples on the last two rows. Only the zero end assignment survived through prime 8147 on each row. At 4111, exactly one of the \(2^{30}\) assignments to the free central bits matched those ends on all four \(W_s\) residues: the all-zero assignment.

| \(n\) | Matches at 3889 | Matches at 3137 | Closed by zero central block | Other branches extending through 3121 |
|---:|---:|---:|---:|---:|
| 8252 | 1280 | 65 | 1 | 0 of 64 |
| 8253 | 1361 | 56 | 1 | 0 of 55 |
| 8254 | 1271 | 83 | 1 | 0 of 82 |
| 8255 | 1301 | 58 | 1 | 0 of 57 |

The joins kept each extension with its originating assignment. After 4111, each step used the eligible remaining prime exposing the fewest unassigned bits after ties, breaking ties toward the larger prime. The central block was **not** forced by 3137 alone: exactly one branch per row had the required zero block, and every other branch failed at least one of the four congruences modulo 3121.

For the zero-block branch, take \(N=n\) for odd \(n\) and \(N=n-1\) otherwise. The assigned zeros covered \([3137,N-3137]\). With \(T=3136\), the largest exact tail bound on the four rows was \(B(8251,3136)=2030967674834224/2063738413561275<1\). Thus a nonzero outermost pair cannot be cancelled while \(M_0=M_1=0\). The odd row must be constant; on an even row, constancy on the \(n\)-point prefix forces the omitted endpoint as well because \(\deg q_F\le n-4\). No nonconstant candidate remains.
