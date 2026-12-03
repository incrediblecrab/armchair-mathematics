REPORT:
**No counterexample exists at \(n=8201\): \(\Delta(8201)\le 3\).** After normalization to \(F(0)=0\), the four seeds \(000,011,101,110\) exhaust the possible aligned tails. The oriented prime-prefix join retained all three 911-stride palindrome constraints without assuming reflection symmetry. Only seed \(000\) survived at \(p=8171\). The search peaked at 18,999 prefixes at \(p=5591\), fell to one at \(p=5581\), and at \(p=4111\) forced \(F(k)=F(8201-k)=0\) for \(0\le k\le4090\).

With \(F(4099),\ldots,F(4102)\) forced to zero, only the 16 bits at weights \(4091\!:\!4098\) and \(4103\!:\!4110\) remained free. All \(65{,}536\) completions were evaluated using the exact integers
\[
S_h=\sum_{j=0}^{8198}(-1)^j\binom{8198}{j}F(h+j),\qquad h=0,1,2,3.
\]
The successive survivor counts were **\(1,1,1,1\)**: \(S_0=0\) alone forced empty support, whose four differences were \((0,0,0,0)\). Undoing normalization adds only the constant-one profile. This excludes a deficit of four or more at \(8201\) only; it does not prove the universal conjecture.
