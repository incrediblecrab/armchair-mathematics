REPORT:
No counterexample or tie occurred in the prime-power window. The exact scan covered **4,571,136** choices of \((s,\ell,r,t)\): \(s\in\{4,5,7,9,11\}\), all 18 primes \(\ell\le61\), \(1\le r<s\), and \(1\le t\le8192\), with \(k=\ell^r\) and \(q=\ell^t\). No restriction was placed on the defect.

The 558 certified integer roots gave **156 digit-test survivors**. The counts at \(t=1,\ldots,7\) were \(109,24,12,6,2,2,1\); none survived at \(t\ge8\). The sole \(t=7\) hit was \(210/128\) for \(32^{1/7}\), which is not reduced. Of the 118 coprime survivors, the deepest were both at **\(t=6\)**: \(97/64\) for \(8^{1/5}\) and \(105/64\) for \(32^{1/7}\).

The largest \(M^2/P^3\) among the 118 was **\(81/140608\)**, at \((s,\ell,r,t,p)=(4,3,1,1,4)\). Here \(4^4-3\cdot3^4=13\), so \(M=243\), \(P=13\cdot4\cdot3\cdot3=468\), and \(M^2-P^3=-102444183\).

The digit filter cannot discard a winner: writing \(x=qk^{1/s}\) and \(w=\min(p,x)\), a win requires \(|d|<w^{2s/3}/(pkq)\), while factoring the difference of powers gives \(|d|\ge s w^{s-1}|p-x|\). Thus \(|p-x|<w^{1-s/3}/(spkq)<1/(2q)\), forcing the scanned block of \(t\) digits to be all zero or all \(\ell-1\). This excludes the entire specified window, not the conjecture outside it.
