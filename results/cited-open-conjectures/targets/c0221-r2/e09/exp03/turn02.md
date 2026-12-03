REPORT:

**The hypothesis holds throughout the uncapped region.** For \(n=3,\ell=2,K=2\) and every \(1\le b\le\min_i r_i\), the ordered-residue block has nullity exactly **3**, both classically and over \(\mathbb Q(q)\). No counterexample to Conjecture 1.1 occurs in these blocks.

The seven exact computations returned staged classical nullities
\[
3b+4\ \longrightarrow\ 4\ \longrightarrow\ 3
\]
after imposing order \(m\), then the \(h=0\) order-\(2m\) rows, then all rows. Three polynomial lifts were checked against every original operator row and remained independent at \(q=0\). The tests included \(m=1001,r=(1,500,1000),b=1\) and, at the other extreme of the tested sizes, a \(660\times270\) block with \(m=33,r=(8,16,32),b=8\).

**Exact certificate for arbitrary parameters.** Write \(U_b=\{u\in\mathbb N^3:|u|=b\}\). For column totals \(r_i+ma_i\), write the original divided-power coefficient as
\[
F_a(u)\prod_i\prod_{t=0}^{a_i-1}(1+q(r_i+mt))^{-1}.
\]
Set \(c_i=(1+q(m+r_i))^{-1}\), \(C=\sum_i c_i\), and \(A_k=c_i+c_j\) for cyclic triples \((i,j,k)\). Classically, set \(q=0\). The entire kernel is parametrized by
\[
\begin{aligned}
E_{ij}(u):=F_{e_i+e_j}(u)
 &=g\,u_j+\frac{g c_i u_k+v_k}{A_k},\\
F_{2e_i}(u)&=-E_{ij}(u)-E_{ki}(u),\\
v_1+v_2+v_3&=-bCg .
\end{aligned}
\]
Thus \(g,v_1,v_2\) are free. All denominators are nonzero in both fields.

To see completeness, the order-\(m\) rows with \(h=0\) give the displayed formula for \(F_{2e_i}\). Those with \(h=1\) equate the three oriented differences \(E_{ij}(u+e_j)-E_{ij}(u+e_i)\) on \(U_{b-1}\). For \(b=1\) this is a singleton; for \(b\ge2\) the \(h=2\) rows equate adjacent values of the common difference. It is therefore a scalar \(g\), giving \(E_{ij}(u)=g u_j+f_k(u_k)\). Every higher order-\(m\) row then cancels.

The \(h=0\) order-\(2m\) equation is \(\sum_{\rm cyc} A_k E_{ij}(u)=0\). Transferring one unit between coordinates shows that the three one-variable functions \(A_k f_k(x)+gA_i x\) have a common slope \(L\). Their intercepts satisfy \(\sum_k v_k=-bL\). Substitution into each remaining order-\(2m\) row gives, up to sign, **\(h(gC-L)\)**. Hence \(h=1\) forces \(L=gC\), and every higher row holds. Orders \(3m\) and above vanish because each column total is below \(3m\).

In particular, \(m=4b+1,\ r=(b,2b,4b)\) has residue-spacing product \(6b^3\) but zero classical–formal rank difference for every \(b\ge1\). Large gaps alone cannot produce a counterexample here; at this layer with positive smaller row degree \(b\), one would need some \(r_i<b\).
