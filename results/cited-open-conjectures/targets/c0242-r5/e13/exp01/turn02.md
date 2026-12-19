REPORT: The endpoint equalities and the two modular tests do **not** exclude every nonconstant profile at \(n=8224\). No counterexample to Conjecture 1.1 was found; the case \(n=8224\) remains open in this search.

After normalizing \(F(0)=0\), the endpoint equations forced \(h=0\). Modulo \(2053\), all \(16{,}384\) choices of \((b,m)\) were joined against all \(1{,}594{,}323\) ternary words \(v\). Only \(b=m=0\) survived, with \(v\) constant \(0\), \(1\), or \(2\). These give \(1+2^{13}+1=8{,}194\) ordered Boolean assignments. Modulo \(4099\), the 36 new bits were all forced to zero, but **all 8,194 assignments survived**. The tests leave 8,118 other bits untouched. Setting them all to zero, every one of the 8,193 nonconstant completions failed the exact zeroth moment.

An explicit witness to the modular test’s limitation is \(F(k)=1\) exactly for \(2053\le k\le2065\). Its four shifted difference rows have residues \((0,0,0,0)\) at each of \(8209,2053,4099\), yet its exact zeroth moment is
\[
M_0=\sum_{k=2053}^{2065}(-1)^k\binom{8224}{k}
=-\binom{8223}{2065}-\binom{8223}{2052}<0.
\]
Thus this profile has deficit **zero**, not four.
