REPORT: The two-prime hypothesis is confirmed. For each \(q\in\{13,23,29,31,37,47\}\), omission is impossible when \(\left(\frac{-t}{11}\right)=\left(\frac{-t}{q}\right)=+1\), where \(t=20n+2\). These six pairs had **zero surviving states** in either step order. The other 49 unordered pairs had 12 to 7,324 survivors. No counterexample to Sun’s conjecture was found; this test rules out omissions rather than producing one.

**Exact certificate for \((11,13)\).** Since \(t\equiv2\pmod4\), it has an integral three-square vector. If any such vector has a zero coordinate modulo 5, permuting that coordinate to the last position gives \(t=u^2+v^2+25w^2\), so Proposition 7.1 gives a representation by \(P\). Otherwise, since \(t\equiv2\pmod5\), all three coordinates are \(\pm2\pmod5\). Up to overall sign this leaves four axes \((1,\pm1,\pm1)\).

There were 66 projective directions modulo 11 and 91 modulo 13 with the required symbol. Each direction admitted exactly two integral steps at its prime. A state consists of one sign axis and one direction at each prime.

| States retained | Per axis | All four axes |
|---|---:|---:|
| Initial | 6,006 | 24,024 |
| Both 11-steps avoid a zero mod 5 | 273 | 1,092 |
| Both direct 13-steps also avoid a zero | 84 | 336 |
| Both 13-steps after the first integral 11-step also avoid a zero | 3 | 12 |
| Both 13-steps after the second integral 11-step also avoid a zero | **0** | **0** |

The rotation matrices, given as exact families, are \(M_r(a,h)/r\), where
\[
M_r(a,h)=(2a^2-r)I+2hh^\mathsf T+
2a\begin{pmatrix}0&-h_3&h_2\\h_3&0&-h_1\\-h_2&h_1&0\end{pmatrix}.
\]
For \(r=11\), take \(a=0\) and all signed permutations \(h\) of \((3,1,1)\) with first coordinate positive (12 matrices). For \(r=13\), take \(a=1,\ h\in\{\pm2\}^3\), or \(a=3,\ h=\pm2e_i\) for \(i=1,2,3\) (14 matrices). Order the parameters lexicographically by \((a,h_1,h_2,h_3)\) to reproduce the first-branch count. Each numerator satisfies \(M_r^\mathsf TM_r=r^2I\); its step is integral exactly when \(M_rv\equiv0\pmod r\). After an 11-step, the 13-direction used for the next test is \([M_{11}v]\pmod{13}\), since division by 11 does not change that projective direction.

**Control:** \(t=22\), \(v=(3,3,2)\), survived in both orders for all 21 pairs drawn from its eligible primes \(\{13,19,23,29,31,43,47\}\). It corresponds to the excluded \(n=1\).
