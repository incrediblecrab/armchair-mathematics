REPORT:

Neither `answer_P` nor `answer_notP` is proved. The insertion rule extends to blocks of \(k\) vertices. I obtained a sharp obstruction to one way of using it: **recovering the block coefficient by a fixed weighted sum of scalar evaluations requires at least \(2^k+1\) evaluations**, even on a Hamiltonian-cycle instance. That bound is attainable over a finite extension of \(\mathbb F_2\). It is not a lower bound on unrestricted circuits.

**Insertion identities.** Write \(H(X)\) for the directed Hamiltonian-cycle polynomial, with a loop as the cycle on a singleton. Over characteristic two, for a fixed root \(\rho\),
\[
H(X)=\sum_{\rho\in S\subseteq V}\det X[S,S]\det X[S^c,S^c].
\]
Indeed, determinant signs disappear, and a cycle cover contributes precisely when \(S\) is a union of its cycles containing the root cycle. A cover with \(c\) cycles therefore occurs \(2^{c-1}\) times; exactly the single cycles survive.

For a nonempty old vertex set with matrix \(A\), let \(u_v,w_v\) be the incoming column and outgoing row of a new vertex \(v\), restricted to old vertices. Over **any** field,
\[
H(X)=[st]H\!\left(A+s u_aw_a+t u_bw_b+
 st(x_{ab}u_aw_b+x_{ba}u_bw_a)\right).
\]
Selecting \(s,t\) from distinct old edges inserts \(a,b\) separately. Selecting \(st\) from one edge inserts them consecutively in either order. Deleting \(a,b\) recovers the unique old cycle and the selection, so each target monomial occurs once. Exact permutation expansion through five vertices confirmed the rooted-minor multiplicities; for total sizes \(3,4,5\), the respective distinct-edge and adjacent counts were \((0,2),(2,4),(12,12)\).

There is also cancellation in a single rank-one update. In \([t^j]H(A+tuw)\), cutting \(j\ge1\) edges leaves \(j\) directed paths, counting isolated vertices. The retained edges determine these paths; the \(u,w\) factors record their ends but not the reconnection. Exactly \((j-1)!\) cyclic orders reconnect them into one cycle. Thus the rank-one update has degree at most two in characteristic two. This multiplicity was checked through six old vertices.

**Block insertion.** Let \(O,B\) be the old and new sets, \(\rho\in O\), \(T=\operatorname{diag}(t_b)\), and \(D=\det(I+TX_{BB})\). For \(S\subseteq O\), define
\[
Q_S=\det\begin{pmatrix}X_{SS}&X_{SB}\\TX_{BS}&I+TX_{BB}\end{pmatrix},
\qquad
G=\sum_{\rho\in S\subseteq O}Q_SQ_{O\setminus S}.
\]
Expanding each new row using either its identity row or its tagged row gives
\[
Q_S=\sum_{U\subseteq B}\left(\prod_{b\in U}t_b\right)
       \det X[S\cup U,S\cup U].
\]
Hence \(G\) has individual tag degrees at most two. To obtain \(\prod_{b\in B}t_b\), the two factors must select complementary new subsets. The resulting sum is exactly the rooted-minor identity on \(O\cup B\), so this coefficient is \(H(X)\). Moreover, since \(D(0)=1\), Schur complementation over rational functions gives
\[
G=D^2H\!\left(X_{OO}+X_{OB}(I+TX_{BB})^{-1}TX_{BO}\right).
\]
Both identities were checked as formal polynomial identities, clearing denominators, for every nonempty old/new split through five total vertices.

**Why fixed evaluations do not give polynomial cost.** Take \(k\ge1\) new vertices and \(2k\) old vertices on the ring \(L_i\to M_i\to L_{i+1}\), with ring weights \(x_i,y_i\). Set \(X_{BB}=0\) and make the \(i\)-th rank-one update equal to \(t_i\) on the rectangle \(\{L_i,M_i\}\times\{M_i,L_{i+1}\}\), zero elsewhere. A Hamiltonian cycle cannot use the loop at \(M_i\), so its predecessor and successor are forced. The ring is the unique old cycle. Consequently
\[
G(t)=\prod_i(x_i+t_i)(y_i+t_i),\qquad
[t_1\cdots t_k]G=\prod_i(x_i+y_i).
\]
In the squarefree \(x\)- and \(y\)-monomial bases, the target coefficient matrix is the complement permutation matrix: it is nonsingular of size \(d=2^k\) and alternating in characteristic two. Each fixed scalar evaluation has matrix \(vv^\mathsf T\), since it gives the same polynomial factor in \(x\) and in \(y\). Rank forces at least \(d\) evaluations. With exactly \(d\), their vectors must be a basis and their weights nonzero, making the target congruent to a nonsingular diagonal matrix. That is impossible: a diagonal matrix with a nonzero entry is not alternating. Thus at least \(d+1\) evaluations are necessary.

For sharpness, take \(L=2^k+1\) and a primitive \(L\)-th root \(z\) in \(\mathbb F_{2^{2k}}\). Number tags from zero. Evaluate at \(t_i=z^{j2^i}\) with weight \(z^{2j}\), for \(0\le j<L\). On tag exponents \(e_i\in\{0,1,2\}\), the geometric sum is one exactly when \(L\mid 2+\sum_i2^ie_i\), and zero otherwise. The only possible multiple is \(L\) itself. Successively taking parity and dividing by two shows \(\sum_i2^ie_i=2^k-1\) forces every \(e_i=1\); the converse is immediate. These \(L\) evaluations therefore extract exactly the desired coefficient.

The fixed-evaluation route is exponential, but the gadget’s target itself needs only \(k\) additions and \(k-1\) multiplications after the inputs. The obstruction does not rule out sharing intermediate circuit gates, and no polynomial-cost sharing construction or formal completeness reduction was obtained.

The turn-4 tag lemmas and turn-5 `hcProbe_strict_bound` received no local Lean errors. Both submissions nevertheless exited unsuccessfully on the supplied prefix’s `coeff d p` errors and downstream vanishing lemma. No clean compilation or axiom audit is claimed.
