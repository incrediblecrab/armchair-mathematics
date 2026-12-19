REPORT:

**The split is feasible: \(L_S(P,15/7)=s_W(P,15/7)=1\) for the prescribed endpoints.** A six-site dictionary design attains the bound with exactly the two prescribed upper masses. Neither moving lower root, \(D(1/4)\) or \(D(1/6)\), is needed.

For the upper bound, both side slacks are nonnegative on \(P\). Using \(Eu=Ev=Euv=0\) gives
\[
0\le E[(7v-5u+2)(u+6-v)]=12-5A-7B,
\]
so \(\min(A,B)\le1\).

**Exact design.** Mix the following two components, scaling both masses and conductances by the indicated weights and merging coincident lower sites:
 
| Upper abscissa \(y\) | Mixture weight | Component \(A\) | Component \(B\) |
|---|---:|---:|---:|
| \(-144/47\) | \(2021/3770\) | \(288/235\) | \(276/329\) |
| \(-61/33\) | \(1749/3770\) | \(122/165\) | \(274/231\) |

Here is a rational formula rebuilding each component. For \(-6\le y\le0\), put \(t=-4y(y+6)/[9(y+10)]\). In the order \(U(y),D(-2),D(0),D(2/5),D(3/4)\), take masses
\[
\frac1{y+22}\left(
1,\ \frac{7(y+9)t}{11},\ \frac{7(y+6)(1-t)}2,\
\frac{-5y(1-t)}2,\ \frac{4(y+42)t}{11}
\right).
\]
They are nonnegative: \(t\ge0\) and \(1-t=(4y^2+33y+90)/[9(y+10)]>0\). Omit zero masses. Direct substitution gives total mass one, \(Eu=Ev=Euv=0\), and
\[
A_y=-2y/5,\qquad B_y=(12+2y)/7.
\]
The lower sites are respectively a vertex, two axis crossings, and the lower-side load tangency.

For each distinct pair set
\[
J_{ij}=\frac{p_ip_j}{21}\bigl(21-4y+10u_i u_j-14v_i v_j\bigr).
\]
On \(U(y),D(z)\) the bracket is \(45-60z\ge0\). On two lower sites it is at least \(12-4y>0\), by checking the corners of the abscissa square \([-2,3/4]^2\) for this bilinear expression. The force balance at every site is exactly
\[
\frac1{p_i}\sum_{j\ne i}J_{ij}(x_i-x_j)
=\frac1{21}\bigl((21-4y-10A_y)u_i,\ (21-4y+14B_y)v_i\bigr)
=(u_i,15v_i/7).
\]

The table weights have mean abscissa \(-5/2\), so the mixed moments are **\(A=B=1\)**. Each upper mass is its table weight divided by \(y+22\), exactly as prescribed.

**This rules out the split mechanism throughout the family, not just at the starting pair.** For any \(-6\le l<-5/2<r\le0\), the same components work with weights \((r+5/2)/(r-l)\) and \((-5/2-l)/(r-l)\). If the upper contact side extends beyond this interval, clip it at \(-6\) or \(0\): those upper points are themselves dictionary axis crossings. Thus varying the two root parameters while retaining the two contact sides cannot produce a counterexample.
