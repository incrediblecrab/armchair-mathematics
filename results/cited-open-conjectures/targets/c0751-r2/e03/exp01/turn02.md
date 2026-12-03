REPORT:

**The minimum-width obstruction is confirmed:** for every integer \(t\ge1\), the proposed normal gives exactly \(m_{S_t}(u)=2t+7\). The family attains the sharp width bound but always has an odd plane direction, so none of its members is a counterexample to Question 1.1.

Take \(p_i=(\cos(2\pi i/13),\sin(2\pi i/13))\) for \(i\in\{3,4,5,7,8,10,11,12\}\), with heights \(0,\ldots,t\) at sites \(3,12\) and height \(0\) elsewhere. Set \(e=p_4-p_3\), \(J(x,y)=(-y,x)\), and \(u=(te/\|e\|^2+\pi Je,1)\). For a base chord \(d=p_j-p_i\), the difference of two projection values is
\[
h_j-h_i+t\,\frac{e\cdot d}{\|e\|^2}+\pi(Je\cdot d).
\]
Both the constant term and the coefficient of \(\pi\) are algebraic. Thus equality requires \(Je\cdot d=0\). Exact cyclotomic enumeration of all 28 base pairs found only \((3,4)\) and \((8,12)\) satisfying this condition; equivalently, these are the distinct-index pairs with \(i+j\equiv7\pmod{13}\).

For \((3,4)\), equality requires \(h_3-h_4=t\), giving exactly the pair \((p_3,t),(p_4,0)\). For \((8,12)\), it would require \(\lvert h_8-h_{12}\rvert=t\sin(4\pi/13)/\sin(\pi/13)>t\), which is impossible. Distinct heights at the same site give distinct values. Hence exactly one pair shares a level among \(2t+8\) points, proving the count for every \(t\). Direct exact counts for \(t=1,2,3,8,13,64\) were respectively \(9,11,13,23,33,135\).

The width profile is \((A,B,C,D)=(2t,0,0,0)\), so \(W=2t\) and \(Q/W=\beta-1\) exactly. Even at this minimum, the single collision persists. The general question remains unresolved.
