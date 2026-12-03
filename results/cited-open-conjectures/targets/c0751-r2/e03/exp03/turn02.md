REPORT:

**No counterexample occurs in this family.** For every integer \(t\ge1\), exactly \(56\) of the \(392t\) oblique secant-line directions are odd. The fraction \(1/(7t)\) is optimal at height diameter \(7t\) on this base, but every member has an explicit odd **plane** direction with \(m_S=32t+15\).

**Plane certificate.** Let \(I=(3,4,5,7,8,10,11,12)\), \(p_i=(x_i,y_i)=(\cos(2\pi i/13),\sin(2\pi i/13))\), and \(H=7t\). Above each \(p_i\) put the heights
\[
T=\{0,H\}\cup\{7j+r:0\le j<t,\ r\in\{1,2,3,6\}\}.
\]
Write \(L_i=2(x_i+y_i)\) and take \(u=(2H,2H,L_3-L_{10})\). The dot products are \(HL_i+h(L_3-L_{10})\). The eight \(L_i\) are rationally independent: in the power basis of \(w=e^{2\pi\mathrm i/52}\), the matrix with columns \(L_i\) in the stated order has determinant **8** on rows \(0,1,3,4,5,6,7,12\). Thus the only repeated dot product is the pair \((p_3,0),(p_{10},H)\). By the paper’s definition, \(m_S(u)=8|T|-1=32t+15\).

**Line counts.** Every positive difference through \(H\) occurs: the four residues have differences \([-5,5]\cap\mathbb Z\), whose translates by \(7j\), \(0\le j<t\), cover \(1,\ldots,H-2\); subtracting \(1\) and \(0\) from \(H\) supplies the last two. For \(F=\sum_{h\in T}X^h\), exact multiplication over \(\mathbb F_2\) gives
\[
X^H F(X)F(X^{-1})
=(1+X^{14})\left(\sum_{j=0}^{t-1}X^{7j}\right)^2
=1+X^{2H}.
\]
Hence only the diameter has odd positive overlap. Distinct base chords cannot share an oblique direction at integer offsets: that would make their chord vectors rational multiples, whereas the eight complex vertices are rationally independent by \(\Phi_{13}\). Each chord and signed difference \(d\ne0\) therefore gives a distinct direction with line count \(8|T|-|T\cap(T+d)|\). Only \(d=\pm H\) is odd, giving \(2\binom82=56\) odd directions. The diameter overlap is necessarily one for any identical integer-height columns, so the fraction cannot fall below \(1/H\).

Direct enumeration gave plane counts \(47,79,143,271\) for \(t=1,2,4,8\), respectively, and exactly 56 odd oblique directions in each case. The vanishing fraction is real; it does not eliminate the odd plane direction or settle Question 1.1 in general.
