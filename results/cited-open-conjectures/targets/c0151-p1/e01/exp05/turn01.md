REPORT:
**The four-layer hypothesis is ruled out in every dimension.** Every graph in this family that passes the energy screen \(9s^+>4n^2\) contains a \(K_4\). In fact, every \(K_4\)-free member satisfies \(s^+\le 3n^2/8<4n^2/9\).

**Exact Fourier computation.** For \(d=2\), I summed the positive eigenvalue squares for all \(64\) ordered pairs of weight subsets. Here \(n=36\), so the screen is \(s^+>576\). Writing \(N=\{1,2\}\) and \(F=\{0,1,2\}\), exactly four pairs passed:

| \(s^+\) | \(J=N\) | \(J=F\) |
|---|---:|---:|
| \(I=N\) | \(606+12\sqrt3\) | \(657\) |
| \(I=F\) | \(692\) | \(729\) |

To reproduce the sum, the coefficient rows for \(j=0,1,2\) are \((1,4,4),(1,1,-2),(1,-2,1)\), and the corresponding multiplicities for residues \(r=0,1,2\) are \((1,0,0),(0,2,2),(2,1,1)\). All four passing pairs have the same \(K_4\) witness: \(u=v=w=(2,2)\), so the fourth step is \(0\in B\) and both diagonals are \((1,1)\in C\).

**Why no larger dimension can succeed.** Put \(Q=3^d\), \(b=|B|\), \(c=|C|\), and let \(k=2b+c\) be the degree. For each fixed ternary character, the four layer eigenvalues sum to zero. Their positive squares therefore sum to at most three times their negative squares: the positive eigenvalues sum to the absolute sum of at most three negative eigenvalues, so Cauchy–Schwarz gives the bound. Summing over characters and using \(\operatorname{tr}(A^2)=nk\) gives \(s^+\le 3nk/4\). Thus passing the screen requires \(k>16n/27>2Q\).

At that degree, choose any \(p\in C\). There are at least \(2b-Q>0\) choices of \(x\in B\cap(p-B)\), giving a triangle in layers \(0,1,2\) with coordinates \(0,x,p\). Each such triangle has at least
\[
|(-B)\cap(p+B)\cap(x+C)|\ \ge\ 2b+c-2Q=k-2Q>0
\]
extensions to layer \(3\). For any extension \(t\), the steps \(u=x,\ v=p-x,\ w=t-p,\ -t\) are in \(B\), and the diagonals \(p,t-x\) are in \(C\). Thus the proposed infeasibility test necessarily has a solution.

The layers are independent, so each passer has \(\omega=4\). Since \(k\le 3n/4\), the same Fourier bound gives \(s^+\le 9n^2/16\), exactly the required bound for \(\omega=4\). Together with the cited triangle-free result, this settles the proposed family, not the general conjecture.
