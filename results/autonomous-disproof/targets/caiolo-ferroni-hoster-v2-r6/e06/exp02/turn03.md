REPORT:
**No counterexample.** For all four settings \((a,\varepsilon)\) and every integer block-size vector \(n_i\ge4\), the rank-9 dual Chow polynomial has **eight distinct negative real zeros**. The circuit and overlap switches interact, but that interaction does not break real-rootedness.

Write \(H^*(x)=(1+x)^8G(x/(1+x)^2)\). At the seed \(n=(4,4,4,4)\), exact flag counts and Theorem 4.9 give:

| \((a,\varepsilon)\) | Rank of first three blocks | Coefficients of \(G\), constant first |
|---|---:|---|
| \((1,0)\) | 9 | 6403, 2148263, 38237841, 90026170, 17130271 |
| \((1,1)\) | 9 | 6387, 2140457, 38061771, 89533110, 17022685 |
| \((2,0)\) | 9 | 6207, 2065887, 36601414, 85892283, 16301316 |
| \((2,1)\) | 8 | 5969, 1977851, 34928074, 81729837, 15469816 |

The seed mixed difference in \(H^*(0)\) is \(5969-6207-6387+6403=\mathbf{-222}\). Across the 24 permutations of \((4,5,7,9)\), it ranges from \(-43514\) to \(-9836\). Independently of that check, **Sturm tests on \(H^*\) itself** gave squarefree degree 8 and variations \((8,0,0)\) at \((-\infty,0,+\infty)\) in all 100 cases: four seed settings and 96 permutation settings.

**Certificate for unbounded block sizes.** At the ordered probes
\[
y=0,\quad -1/128,\quad -1/8,\quad -1/2,\quad -8,
\]
the signs of \(G(y)\) are respectively \(+,-,+,-,+\) for every \(n_i\ge4\). To certify this, I expanded each evaluation in the basis \(\prod_i\binom{n_i-4}{\ell_i}\). A nonfull block in a flat contains at most three elements: four already exhaust its slot rank. Thus a flag’s transition from \(c_i\) elements to the full block contributes \(\binom{n_i}{c_i}\) with \(c_i\le3\), so only \(0\le\ell_i\le3\) are needed.

I computed these coefficients by the lower-flat recurrence of Propositions 4.6–4.7, weighting type \(c\) inside type \(b\) by \(\prod_i\binom{b_i}{c_i}\). At **each** probe, after applying the indicated sign and clearing the denominator by \(\operatorname{den}(y)^4\), exactly 868 of the 1024 coefficients across the four settings were positive, 156 were zero, and none were negative. The minimum constant-basis coefficients across settings were respectively \(5969,\ 1983747328392,\ 608817168,\ 24004866,\ 23738269689\), making all five signs strict.

The four intervening intervals therefore each contain one root of the quartic \(G\). Each such root \(y<0\) gives two distinct negative reciprocal roots of \(H^*\), since \(x+x^{-1}=1/y-2<-2\). This rules out the proposed family, not a counterexample elsewhere in Conjecture 7.3.
