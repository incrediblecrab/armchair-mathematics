REPORT:

Neither `answer_P` nor `answer_notP` was proved. The first-falsified-clause construction gives a linear-in-placeholder VNP refutation over every field. The missing step is a lower bound on **unrestricted circuit size** for the resulting polynomial, not on its degree or number of monomials.

For a clause \(j\) on distinct variables \(S_j\), let \(b_j\) be its falsifying pattern, put \(L_1(z)=z\), \(L_0(z)=1-z\), and set \(q_j(x)=\prod_{i\in S_j}L_{b_j(i)}(x_i)\). If the CNF is unsatisfiable, every assignment \(e\) has a first falsified clause \(j(e)\). The certificate is
\[
H(x,u)=\sum_e u_{j(e)}\prod_{i\notin S_{j(e)}}L_{e_i}(x_i).
\]
Thus \(H(x,0)=0\). Substituting \(u_j=q_j(x)\) restores exactly the missing factors in each summand, since \(e_i=b_{j(e)}(i)\) on that clause. Consequently
\[
H(x,q(x))=\sum_e\prod_iL_{e_i}(x_i)
=\prod_i\big((1-x_i)+x_i\big)=1.
\]
This is an identity in \(\mathbb Z[x]\), with no Boolean quotient or division. Turn 2 gives the Lean proof `fcH_subst`.

The VNP verifier scans the clause list. At clause \(j\), it tests \(q_j(y)\); on Boolean witnesses this is exactly the falsification indicator. The selected branch contributes \(u_j\) times the remaining indicator factors, and the other branch continues the scan. For \(v\) variables, \(m\) placeholders and a list of length \(L\), `fcCost_scan` bounds both verifier gates and total degree by \(1+L(12+28v)\), counting variables and constants as gates. There are \(2v+m\) verifier variables. Turn 4’s `fcFamily_vnp` uses exponent \(64\) when \(v,m,L\le t\) at family index \(t\). **The gate bound is for the verifier, not for \(H\).**

The pigeonhole example gives a concrete test of the lower-bound route. Use \(k\) ordinary rows, one extra row and \(k\) columns. Require each ordinary row to be nonempty and each column to contain at most one selected entry; put the extra row’s nonemptiness clause last. An assignment passing the prefix must select exactly one entry in every ordinary row and column, leaving the extra row empty. Conversely, every permutation gives one such assignment. Setting only the last placeholder to \(1\) and the others to \(0\) therefore gives
\[
T(x)=\sum_{\pi\in S_k}\prod_i
\left(x_{i,\pi(i)}\prod_{j\ne\pi(i)}(1-x_{ij})\right).
\]
In \(T(tx)\), each summand contributes \(k\) explicit factors of \(t\); every remaining factor has constant term \(1\). Hence \([t^k]T(tx)=\operatorname{perm}(x)\). Turn 7 gives the generic last-clause specialization (`fcH_last`) and the permutation identity (`fcPHPTail_eq`, `fcPHPTail_permanent_term`) separately; the reindexing from the concrete CNF to those lemmas was not formalized.

There is a specific limitation: **in characteristic two, the entire specialization \(T\) has polynomial-size circuits.** It is the determinant of the matrix with entries \(x_{ij}\prod_{\ell\ne j}(1-x_{i\ell})\), because permutation signs disappear. Thus this specialization cannot yield the required all-field lower bound. It does not show that the full \(H\) is easy.

The cited declarations had no local Lean errors in their indicated turns, but no whole-file build or axiom audit succeeded: the supplied prelude failed at `coeff d p` in `sum_plugBits_eq_support_sum` and downstream in `sum_plugBits_zero_of_degree_lt`. The construction supplies a lower-bound target, not a separation or collapse.
