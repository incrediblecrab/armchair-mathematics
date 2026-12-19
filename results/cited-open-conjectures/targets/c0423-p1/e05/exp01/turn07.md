REPORT:

No counterexample was found. Every prime in both exhaustive searches gave an integer triple for \(n=(p-1)/10\), verified by substitution into \(P\).

| Progression and range | Primes tested | Largest least successful \(w\) | Unique \(p\) attaining it |
|---|---:|---:|---:|
| \(B=7,\quad 10{,}000{,}001<p\le 10^{10}\) | 2,367,140 | 93 | 4,573,597,991 |
| \(B=67,\quad 10{,}000{,}001<p<2^{64}\) | 2,497 | 105 | 1,542,791,735,635,773,431 |

The two record cases have the exact certificates
\[
P(-9547,-525,-618)=457359799,\qquad
P(-174677912,18532775,18532670)=154279173563577343.
\]
In each case, every earlier \(w\ge0\) had a prime \(q\equiv3\pmod4\) of odd valuation in \(2p-25w^2\).

**The small-prime density prediction holds, but its survivors include many actual representations.** For \(B=47\) and \(p=547063237991\), exactly \(34{,}686\) of \(209{,}202\) slices survived the selected tests. Factoring the survivors showed that \(19{,}798\) distinct nonnegative \(w\) gave sums of two squares, with \(r_f(2p)=711{,}504\). One slice even survives the selected tests for *every* \(B\): at \(w=21\), \(25w^2-1=2^4\cdot13\cdot53\), so no selected prime can divide \(2p-25w^2\). This single slice gave an actual representation for 1,172 of the 2,497 primes at \(B=67\).

There is also a uniform limit on what the sieve can rule out. Put \(N=\lfloor\sqrt{2p}/5\rfloor+1\) and \(\delta_B=\tfrac34\prod_{q\le B,\ q\equiv3\ (4)}(q-1)/(q+1)\), over primes \(q\). Counting root classes by CRT and checking 325 finite intervals certified \(S_B\ge N\delta_B/2\) for **every** admissible \((B,p)\). Including higher prime-power roots sharpened this to \(\lvert S_B/(N\delta_B)-1\rvert<10^{-4}\) for every \(B\ge547\).

Thus maximizing local blocking works as predicted, but it looks unpromising as a route to a counterexample. The exact representation searches favor the conjecture; the survivor bound alone does not prove it.
