REPORT:

**The hypothesis holds.** For \(n=6\), the exact maximum of the rank-unrestricted transverse Gram relaxation is \(15/8\). Consequently every parallel qubit strategy satisfies \((S_1+S_2)/2\le 21/32=S_C(6,2)\). There is no strict counterexample at \(n=6\).

For the exact certificate, write \(F=\mathbb E_s\sqrt{q(s\cdot a)^2+(1-q)s^\top Gs}\). Jensen gives \(F^2\le 6q\le225/64\) for \(q\le75/128\). Above that cutoff, the Turn 3 verifier covered the entire sorted parameter domain with **74 rational Gram-dual boxes and 22 endpoint boxes**, at maximum subdivision depth 10.

The dual check uses positive weights \(u_s\) on the 32 antipodal sign classes. With \(K=\mathbb E[u_s ss^\top]\), Cauchy–Schwarz gives
\[
F^2\le \mathbb E[1/u_s]\bigl(q\,a^\top Ka+(1-q)\operatorname{tr}(KG)\bigr).
\]
Each witness supplies a rational diagonal majorant of \(K\), so the bound applies to **every** feasible \(G\succeq0\), regardless of rank. Exact Bernstein-coefficient checks bound the resulting polynomial over each whole box, not just at sampled points. The largest certified squared bound among the 74 boxes was
\[
\frac{415400066201}{118204489728}<\frac{225}{64}.
\]
The endpoint boxes use \(q\ge7/8\) and \((a_1+\cdots+a_5)/5\ge19/20\). Separating the zero and nonzero total-sign shells bounds \(F/\sqrt q\) by \(15/8+(9553/10560)r\), where \(r=(1-q)/q\). Since \(9553/10560<105/116\le(15/8)/(\sqrt{1+r}+1)\), this gives \(F\le15/8\) there as well.

The search approached the cap with five axial unit decoders and one transverse unit decoder. Their exact objective is \((10+5\sqrt{1+8q}+\sqrt{1+24q})/16\), increasing to \(15/8\) at \(q=1\). The physical score bound is also sharp: encoding the majority bit in the computational basis, copying that basis bit to both outputs, and measuring \(Z\) gives both receivers exactly \(21/32\), not more.

Averaging the seven one-coordinate deletions gives \(F_7\le(7/6)(15/8)=35/16\), hence the same mean-score cap \(21/32=S_C(7,2)\) for \(n=7\). This rules out sharing at both sizes; it does not settle \(n\ge8\) or refute the paper’s open-ended observation.
