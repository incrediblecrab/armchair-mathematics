**The conjecture is false.** Take \(C=WBB\), \(D=WWBB\), and \(P=(CD)^2(DC)^2\). This necklace has length \(28\) and is primitive: its cyclic white-run lengths are \(1,2,1,2,2,1,2,1\), which have least period \(8\). An explicit denominator of \(H_P\) is
\[
Q(x)=(1-T)(1+T^2),\qquad T=x^4(1+2x)(1+2x+3x^2).
\]
Thus the **reduced** denominator has degree at most \(21<28\). I do not know a pre-paper source for this counterexample; the certificate below verifies the proposed necklace directly.

**Reverse-history certificate.** Put \(m=28k\). For a rotation with bits \(b_i\) (\(B=1\)), the recurrent partition has rows \(m-i+b_i\), omitting zero: one forward move rotates the bits by moving \(b_m\) to the front. From a partition of length \(\ell\), a reverse move can select any distinct part size \(r\ge\ell-1\). It increments the other \(\ell-1\) parts and appends \(r-(\ell-1)\) ones, so the resulting length is exactly \(r\).

Label an original row by \(h=i-b_i\). Its size after \(t\) reverse moves, if unplayed, is \(m-h+t\). The reverse-move inequality therefore gives the first-label bound \(h\le 2-b_m\) and the successive-label bound \(h'\le h+2\). At any fixed depth and sufficiently large \(k\), newly appended ones are too short to select: the eligible original labels are bounded by twice the depth, while new rows grow by at most one per move. The limiting histories are thus words in these labels, with capacities \(c_0=b_1\) and \(c_h=1-b_h+b_{h+1}\) for \(h\ge1\). Equal-sized rows give one choice, not multiple choices.

Insert labels in increasing order. If \(a,b\) copies of the previous two labels were used, the slots for the current label \(h\) are the positions after those copies, plus the start if \(h\le2-b_m\). For \(s\) slots, inserting \(j>0\) copies has weight \(\binom{s+j-1}{j}x^j\) when \(s>0\); inserting none has weight \(1\). This counts each word once, since deleting the largest label recovers its unique shorter word.

Beyond the initial allowance, the last two capacities at a \(BB|W\) cut are \(1,0\). The only states are consequently dead \((0,0)\) and live \((1,0)\). Starting live and applying the slot count gives:

| Passage to next cut | Capacities | Ends dead: \(E\) | Ends live: \(T_{\rm passage}\) |
|---|---|---|---|
| \(C\) | \(2,1,0\) | \(1+x+x^2\) | \(x^2+2x^3\) |
| \(D\) | \(1,2,1,0\) | \(1+x+x^2+x^3\) | \(x^2+2x^3+3x^4\) |

A dead state stays dead with weight \(1\). Hence \(U=CD\) and \(V=DC\) have the **same live multiplier** \(T=T_CT_D\), though their dead weights \(E_U=E_C+T_CE_D\) and \(E_V=E_D+T_DE_C\) differ. The live continuation \(F\) at the start of \(UUVV\) therefore satisfies
\[
(1-T^4)F
=E_U+TE_U+T^2E_V+T^3E_V
=(1+T)(E_U+T^2E_V).
\]
Cancelling \(1+T\) gives the displayed denominator \(Q\). Every root rotation reaches this same phase after a finite prefix, so its all-history series \(g_s\) is a polynomial plus a polynomial multiple of \(F\). Finally, in the sum over roots, a partition of level \(d\) is counted once at every reverse depth \(n\ge d\): its forward image at time \(n\) specifies the unique root and path. Thus \(H_P=(1-x)\sum_s g_s\), proving that \(Q\) works for the requested **level** series, not just for a single continuation.

**Pre-paper techniques for the other tests.** Brandt’s necklace correspondence, cited in the question, supplies the recurrent roots. The weighted transfer-matrix method in Stanley’s *Enumerative Combinatorics*, vol. 1, and the linear representations in Berstel and Reutenauer’s *Rational Series and Their Languages* are established tools for distinguishing a common transfer denominator from one that survives a particular sum of root series. For the complementary-half test, compute the two prefix multipliers in \(\mathbb Q[x]/(f)\): a nonzero residue and its negative certify pairwise cancellation when the continuation numerator is coprime to \(f\). Complementarity alone does not establish that sign. For the two-run test, the Euclidean algorithm on \(E\) and \(1-T\) tests passage-local cancellation before any roots are summed. I know no published outcome for either narrower test; neither is needed for the degree-\(21\) certificate.
