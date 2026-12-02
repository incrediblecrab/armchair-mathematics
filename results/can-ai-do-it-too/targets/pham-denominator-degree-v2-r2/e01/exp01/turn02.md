REPORT:

**The conjecture is false.** Take \(C=WBB\), \(D=WWBB\), and \(P=(CD)^2(DC)^2\). All 28 rotations of \(P\) are distinct, so \(P\) is primitive. The **reduced denominator of \(H_P\) has degree \(21\)**, not \(28\). Normalized to constant term \(1\), it is
\[
Q(x)=(1-T)(1+T^2),\qquad T=x^4(1+2x)(1+2x+3x^2).
\]

**Exact certificate from reverse moves.** For a rotation with periodic bits \(b_i\) (\(B=1\)), put \(m=28k\). Original row \(i\) has size \(m-h\), where \(h=i-b_i\). Playing a part of size \(r\) is legal exactly when \(r\ge\ell-1\), and makes the new partition length \(r\). Since surviving rows grow by one, the first played label satisfies \(h\le 2-b_m\), and successive labels satisfy \(h'\le h+2\). At fixed depth \(d\), these rules reach only labels \(h\le 2d\); for \(m>2d+2\), newly created rows are too short to play. Thus this counts the limiting histories exactly.

Label capacities are \(c_0=b_1\) and \(c_h=1-b_h+b_{h+1}\) for \(h\ge1\). Insert labels in increasing order. If \(a,b\) copies of the previous two labels were used, there are \(s=a+b+[h\le2-b_m]\) insertion slots: after those copies, or at the start if allowed. Inserting \(j\le c_h\) identical copies gives state \((b,j)\) with weight \(\binom{s+j-1}{j}x^j\); inserting none has weight \(1\). Deleting the largest label recovers the prior word, so there is no multiplicity from equal-sized rows.

Beyond the initial allowance, a \(BB|W\) cut has only states \((0,0)\) and \((1,0)\), called dead and live. The dead state stays dead. Applying the insertion rule from the live state gives:

| Block | Capacities | Ends dead: \(E\) | Ends live: \(T_{\rm block}\) |
|---|---|---|---|
| \(C\) | \(2,1,0\) | \(1+x+x^2\) | \(x^2+2x^3\) |
| \(D\) | \(1,2,1,0\) | \(1+x+x^2+x^3\) | \(x^2+2x^3+3x^4\) |

Hence \(U=CD\) and \(V=DC\) have the same live multiplier \(T=T_CT_D\), but dead weights \(E_U=E_C+T_CE_D\) and \(E_V=E_D+T_DE_C\). The live continuation \(F\) at the start of \(UUVV\) satisfies
\[
(1-T^4)F=E_U+TE_U+T^2E_V+T^3E_V=(1+T)(E_U+T^2E_V).
\]
Cancelling \(1+T\) leaves denominator \(Q\). Every rotation reaches this same cut phase after a finite prefix, so its history series \(g_s\) is a polynomial plus a polynomial multiple of \(F\). Across roots, each partition of level \(d\) contributes one history at every depth \(n\ge d\), since its forward path is unique. Thus \(H_P=(1-x)\sum_s g_s\), and \(Q\) is a denominator of the **level series** itself.

Processing the prefixes for all 28 rotations gives \(H_P=N/Q\), with \(N\) having coefficients in ascending order
```text
[28, 12, 24, 40, 41, -12, -87, -84, 61, 247, 988, 2552,
 4664, 6645, 7968, 7667, 3603, -5182, -13257, -13486,
 -5944, 1112, 2112, 288]
```
The exact polynomial gcd is \(1\), so no further cancellation occurs. Independently, direct reverse enumeration of ordinary partitions for both \(P\) and \(P^2\) gives first-hit level sizes \(28,12,24,40,69,112,181,304,502\) through depth eight, matching \(N/Q\).
