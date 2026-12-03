REPORT:

**Split \(E_6(2)\) on the 139,503 cosets of \(P_1\) is not a counterexample.** The exact derangement proportion is
\[
\delta=\frac{86\,510\,961\,089\,572\,346\,265\,600}
             {214\,841\,575\,522\,005\,575\,270\,400}
      =\frac{109708076}{272449359}
      \approx 0.4026732762.
\]
It exceeds \(89/325\) by exactly \(67497821/523941075\). This rules out the proposed action without deciding Question 2.24 in general.

**Certificate.** Use simple coroot coordinates with diagram edges \(13,34,24,45,56\). The reflection \(s_i\) replaces \(x_i\) by \(-x_i+\sum_{j\sim i}x_j\) and leaves the other coordinates unchanged. A word `123` means \(s_1s_2s_3\). Take \(W=\langle s_1,\ldots,s_6\rangle\) and \(V=\langle s_2,\ldots,s_6\rangle\), the Weyl group of the \(P_1\) Levi.

For each class representative \(w\), enumerate \(T_w=(2w-I)^{-1}\mathbb Z^6/\mathbb Z^6\) by taking the additive closure of the columns of \((2w-I)^{-1}\) modulo \(\mathbb Z^6\). Mark a point if its full \(W\)-orbit meets \(T_v\) for any of the 18 conjugacy-class representatives \(v\) of \(V\). The 25 ambient tori yielded **64 distinct semisimple orbits: 28 marked and 36 unmarked**. The last column counts unmarked *elements*, not orbits.

| \(w\) | \(\lvert C_W(w)\rvert\) | \(\lvert T_w\rvert\) | \(b_w\) |
|---|---:|---:|---:|
| `id` | 51840 | 1 | 0 |
| `1` | 1440 | 3 | 0 |
| `12` | 192 | 9 | 0 |
| `13` | 216 | 7 | 0 |
| `123` | 36 | 21 | 0 |
| `125` | 96 | 27 | 0 |
| `134` | 32 | 15 | 0 |
| `1234` | 10 | 31 | 0 |
| `1235` | 24 | 63 | 0 |
| `1245` | 16 | 45 | 0 |
| `1356` | 108 | 49 | 36 |
| `2345` | 36 | 27 | 0 |
| `12345` | 8 | 51 | 0 |
| `12346` | 10 | 93 | 60 |
| `12356` | 36 | 147 | 108 |
| `13456` | 12 | 63 | 60 |
| `123456` | 12 | 91 | 90 |
| `234254` | 96 | 25 | 0 |
| `1234254` | 12 | 45 | 0 |
| `12342546` | 9 | 73 | 72 |
| `123142345465` | 72 | 63 | 54 |
| `234234542345` | 1152 | 81 | 0 |
| `1234234542345` | 96 | 135 | 0 |
| `12342345423456` | 36 | 189 | 180 |
| `123142314542314565423456` | 648 | 343 | 270 |

**Why the sum counts all derangements.** If \(g=su\) fixes a coset, its semisimple part \(s\) lies in a conjugate of \(P_1\) and is conjugate into its Levi, so \(s\) is marked. Conversely, put a marked \(s\) in the Levi. Its connected algebraic centralizer \(C\) meets the parabolic in a rational parabolic of \(C\), whose rational points contain a Sylow \(2\)-subgroup of \(C^F\). Thus \(u\) can be conjugated into that parabolic while keeping \(s\) fixed. Fixing some coset therefore depends only on whether \(s\) is marked.

For each unmarked \(s\), the number of unipotent elements of \(C^F\) equals the number of rational maximal tori of \(C\), precisely the rational maximal tori of the ambient group containing \(s\). Counting pairs \((s,\mathbf T)\) thus counts each possible unipotent part with the correct multiplicity. There are \(\lvert G\rvert/(\lvert C_W(w)\rvert\lvert T_w\rvert)\) rational maximal tori of type \(w\), so the exact proportion is \(\sum_w b_w/(\lvert C_W(w)\rvert\lvert T_w\rvert)\). Nine rows contribute; in particular, **every nonidentity element** of both the order-73 torus and the order-91 Coxeter torus is unmarked.
