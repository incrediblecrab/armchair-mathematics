REPORT:

**The four-index hypothesis is false.** For
\[
S=\{0,1,2,5,7,12,15,22,26,35,40,51,53\},
\]
every one of its \(\binom{13}{4}=715\) quartets admits a primitive integer progression with positive step \(q>1{,}048{,}576\). The smallest certified step was \(1{,}050{,}168\): at indices \(0,1,5,53\), the progression \(4{,}791{,}721+1{,}050{,}168n\) gives \(2189^2,2417^2,3169^2,7775^2\), respectively.

**To reproduce all 715 certificates:** for each quartet \(i<j<k<l\), set \(d=\gcd(j-i,k-i,l-i)\) and \((a,b,c)=(j-i,k-i,l-i)/d\). Put \(A=a(c-b)\), \(B=b(c-a)\), and \(P=(ab,abc)\) on \(E:y^2=x(x+A)(x+B)\). Try \(R=P\) and the integral points \(R=(x,y)\) with \(-726\le x\le324\) and \(y\ge0\). For \(1\le |t|\le5\), form \(W=P+[2t]R\), skipping infinity, and reduce
\[
\frac{x(W)-ab}{dabc}=\frac qv,\qquad v>0.
\]
Accept only if \(q>1{,}048{,}576\) and all four integers \(v+(n-i)q\) are positive perfect squares, checked by integer square root. Every quartet passes. The initial term is \(v-iq\), coprime to \(q\) because the fraction was reduced.

**This is not a counterexample to the conjecture.** Each of the 715 recorded progressions had exactly four hits in 57 terms, versus 12 for \(1+24n\). In fact, no primitive progression realizes all of \(S\): González-Jiménez and Xarles show that its subset \(\{0,1,2,5,7\}\) forces \(1+24n\), but at index \(53\) that gives \(35^2<1273<36^2\). The four-index exclusions therefore cannot settle this window; the conjecture remains unrefuted.
