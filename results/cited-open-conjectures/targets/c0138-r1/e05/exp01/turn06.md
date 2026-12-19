REPORT:

**No counterexample occurs in the 24 specified signed quartic equations, at any denominator.** Their 25 positive solutions with \(\gcd(p,kq)=1\) are exactly the original seeds. Nine have \(q\ge2\), and only one of those is a convergent.

| \(k\) | Signed defects \(d\) solved | Positive primitive solutions | With \(q\ge2\) |
|---:|---|---:|---:|
| 13 | \(-428,-207,-127,-12,3,68,243,417\) | 8 | 4 |
| 29 | \(-463,-383,-28,-13,52,161,227\) | 8 | 4 |
| 61 | \(-351,-60,-45,20,195\) | 5 | 1 |
| 109 | \(-108,-93,-28,147\) | 4 | 0 |

**The only repeated defect is \(3^4-29\cdot1^4=7^4-29\cdot3^4=52\).** The second representation is a convergent of the irrational \(29^{1/4}\), certified by \(41^4=2{,}825{,}761<29\cdot18^4=3{,}044{,}304<43^4=3{,}418{,}801\). It also gives the largest \(M^2/P^3\) among the nine solutions. But \(M=2349\), \(P=52\cdot7\cdot29\cdot3=31668\), and both readings fall short:
\[
\frac{2349^2}{31668^3}=\frac{243}{1{,}398{,}627{,}776}<1,
\qquad
\frac{2401^2}{31668^3}=\frac{16{,}807}{92{,}590{,}789{,}824}<1.
\]

**Why the exclusion has no denominator cutoff:** PARI was unavailable. Instead, reduction by two explicit units for each \(k\) gave 160 representatives covering all solutions. A Baker–Wüstholz bound put the remaining relative-unit exponent \(b\) below \(10^{40}\); certified angle intervals reduced \(128\le b<10^{40}\) to one residue class per representative, none meeting that range. Exact ring arithmetic for \(0\le b<128\) recovered only the seeds, independently confirmed by an exact continued-fraction enumeration over the denominator bounds implied by those exponents. Thus the repeated-defect strategy is exhausted **for these seeds**; the general conjecture remains open.
