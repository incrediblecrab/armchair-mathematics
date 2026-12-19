REPORT:

**The four-offset hypothesis is false.** The support
\[
S=\{0,3,8,12,17,24,35,41,42,51,52,53,56\}
\]
passes the known affine-window bounds, yet **all \(\binom{13}{4}=715\) quadruples are individually realizable by four positive integer squares with positive common step**. There are no unresolved quadruples. This is not a counterexample to the paper’s conjecture: the progressions can differ between quadruples, and no single progression realizing all 13 indices was found. The benchmark is \(Q(57;24,1)=12\).

The proposed seed obstruction is valid. For \(y^2=x(x+1)(x+9)\), the two isogeny-descent images have sizes \(4\) and \(1\): the first realizes the squareclasses \(\{1,-1,3,-3\}\), and the dual’s only nontrivial candidate, \(2\), would require \(2u^4-20u^2v^2+32v^4\) to be a square. Modulo \(128\), no pair with at least one of \(u,v\) odd satisfies this. Thus the rank is zero. Good reductions at \(5\) and \(7\) both have order \(8\); the eight evident rational points exhaust the torsion and have finite \(x\)-coordinates \(\{-9,-3,-1,0,3\}\). This rules out the original support containing \((0,14,42,56)\), but not the support above.

**Reproducible certificate.** At affine-window lengths \(4,7,12,15,22,26,35,40,51,52\), the maximum occupancies of \(S\) are respectively \(3,4,4,6,7,7,8,9,11,11\). To reconstruct the integer witnesses for every quadruple:

1. For \(i<j<k<l\) in \(S\), put \(h=\gcd(j-i,k-i,l-i)\) and \((b,c,d)=(j-i,k-i,l-i)/h\). On \(E:y^2=(x+bc)(x+bd)(x+cd)\), take \(P=(0,bcd)\).
2. Set \(R=P\) unless \(d=b+c\). In those 19 symmetric placements, scan \(n=1,\ldots,12\), then \(1\le v<bcn^2\) in increasing order with \(\gcd(v,n)=1\). Take the first pair for which \(w^2=v(v+b^2n^2)(v+c^2n^2)\) is a square, with \(w>0\), and set \(R=(v/n^2-bc,w/n^3)\).
3. Take the first \(m\ge1\) for which \(P+2mR\) has finite \(x>0\). Write \(x/(hbcd)=U/D\) in lowest terms and set \(q=UD,\ a=D^2-iq\). In **every** case, direct integer square-root checks gave \(a+sq>0\) and \(\lfloor\sqrt{a+sq}\rfloor^2=a+sq\) at all four offsets \(s\).

The first successful \(m\) was always at most \(9\); the counts for \(m=1,\ldots,9\) were \(304,245,93,40,25,3,1,2,2\). Thus the failure is not an inconclusive rank computation: **no obstruction based on the impossibility of one quadruple can eliminate this support.**
