REPORT:

**Conjecture 1 is false.** For the same fixed \(B,H\), the proposed dense \(\Gamma\) is feasible at trace \(37/20\), while the infimum over all \(\Gamma\) with exactly one nonzero per column is \(2\). The gap is at least \(3/20\), independent of whether the unrestricted infimum is attained.

Take
\[
B=\operatorname{diag}(1/2,2/3),\quad H=\operatorname{diag}(2,1),\quad
\Pi=\operatorname{diag}(5/4,3/5),\quad
\Gamma=\begin{pmatrix}9&5\\4&6\end{pmatrix}.
\]
Writing \(d_i=(1+h_i^2\pi_i)^{-1}\), equation (23) uniquely gives
\[
J_{rs}=\sum_i\Gamma_{ir}\Gamma_{is}\frac{b_rb_s-d_i}{1-b_rb_s}.
\]
Here \((d_1,d_2)=(1/6,5/8)\). Exact substitution yields
\[
J=\begin{pmatrix}1&3/4\\3/4&4/5\end{pmatrix},
\qquad \det J=19/80>0.
\]
Since \(J_{11}=1>0\), this certifies \(J\succ0\) at \(\operatorname{Tr}\Pi=37/20\).

**Sparse lower bound.** If the two columns use distinct rows, \(J\) is diagonal and \(J_{rr}>0\) requires \(d_i<b_r^2\) on the row assigned to column \(r\). The assignment \((1,2)\) therefore requires trace \(>3/4+5/4=2\); the assignment \((2,1)\) requires trace \(>3+5/16=53/16\). If both columns use row \(i\), with nonzeros \(x,y\), the same entry formula gives
\[
\det J=\frac{x^2y^2}{60}(1-d_i)(1-9d_i).
\]
Since \(0<d_i\le1\), positivity requires \(d_i<1/9\), hence \(\pi_i>8/h_i^2\): the threshold is \(2\) on row 1 and \(8\) on row 2. This exhausts all four supports.

The sparse bound is sharp: \(\Gamma=I_2\) and \(\Pi=\operatorname{diag}(3/4+t,5/4+t)\) give \(J\succ0\) for every \(t>0\), with trace tending to \(2\) as \(t\downarrow0\). Thus even a sequence of sparse feasible solutions cannot match the dense witness.
