REPORT:

**No counterexample exists in the proposed rank-two family.** For every \(r\equiv1\pmod3\) in the search, including both proposed residue classes modulo 9, the sequence has a zero-sum subsequence of length \(D=2r+1\). At most four sites need contribute anything other than two terms. This rules out the hypothesis, not counterexamples to the conjecture elsewhere.

The nine-row-type seed had **0 misses among 243 reduced multiplicity profiles**. For an explicit example where the automatic repair fails, take \(r=7\), \(V=U\), and rows of \(U\) in this order:
\[
(0,0),(0,0),(1,0),(2,0),(2,0),(2,1),(2,2).
\]
Set \(B=-I+UU^\top\) and \(w=\mathbf1+U(1,0)^\top\). Direct indexed-subsequence counting on the 29 terms gives **\(N_{15}=9{,}792+13{,}476=23{,}268\)**, without and with the marker respectively.

The all-rank exclusion uses the integer deviation \(d_i=x_i+j_i-2\). Write \(A=I+V^\top U\), \(s=\sum_i v_i\), and \(b=V^\top(\mathbf1-w)\). For fixed \((\varepsilon,t)\), the allowed deviations are \(0,\pm2\) if \(u_i\cdot t+\varepsilon w_i=0\), and \(0,\pm1\) otherwise. The exact length and checksum requirements are
\[
\left(\sum_i d_i,\sum_i d_iv_i\right)=
\begin{cases}(1,s-At)&\varepsilon=0,\\(0,b-At)&\varepsilon=1.\end{cases}
\]
If \(b\in\operatorname{im}A\), zero deviations suffice. If \(A\) has rank one and the filter fails, choose \(u_i\) nonzero on \(\ker A\). If all \(v_j\in v_i+\operatorname{im}A\), solve \(At=s-v_i\) and vary \(t\) in its fiber to allow \(d_i=1\). Otherwise choose \(j\) outside that coset and solve \(b-At=\pm(v_j-v_i)\). Somewhere on this fiber the two marked forms are both zero or both nonzero, allowing opposite deviations of equal magnitude.

For \(A=0\), normalize \(b=(1,0)\). Two distinct \(v\)-values on the same horizontal line give the same marked pair repair if either site has \(u_i\ne0\). Otherwise each line containing an active site (\(u_i\ne0\)) has only one occupied \(v\)-value. There are two or three such lines because \(V^\top U=-I\). Discard triples of equal \(v\), retaining an active representative in each active group: discarded sites take \(d_i=0\), and \(s\) is unchanged.

The remaining finite check tracked \((\sum d_i,\sum d_iv_i)\) by exact addition. With two active groups, independent representatives let their vanishing statuses be prescribed separately; retained group sizes \(1,2,3\) guarantee every deviation sum of magnitude at most \(2,2,4\), respectively. With three groups, choose \(t\) making all three representatives nonvanishing; each size-\(m\) group then supplies every integer in \([-m,m]\). Inactive groups supply the even integers in \([-2m,2m]\). The unmarked target \((1,s)\) was reached in **all 1,458 two-group configurations and all 216 three-group configurations**.
