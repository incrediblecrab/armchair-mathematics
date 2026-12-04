I know no proof of `answer_P` or `answer_notP`. A positive answer would separate VP from VNP over \(\mathbb Q\); a negative answer would exhibit a field where they coincide. Neither is known to me. **The \(q=4,\ k=2\) test does have a field-independent answer: the full affine Gram space contains no matrix of rank two or less.** This is an informal partial result, not a Lean proof of either target.

### 1. Gram rank: a lower bound that survives all choices of flattening

Over any field, the minimum rank of the stated Gram matrix is exactly the minimum number of products of degree-\(k\) forms. A rank-\(r\) matrix is a sum of \(r\) outer products; reading each vector as a coefficient vector gives the polynomial product decomposition. Conversely, each product gives one outer product. No symmetrization or division by two is needed. Yabe’s work on *bi-polynomial rank and determinantal complexity* is directly relevant.

For \(q=4,\ k=2\), **delete the same alphabet symbol in all four variable groups** by setting its variables to zero. The four evaluation points exhaust \(\mathbb F_4\). Every nonconstant affine polynomial permutes \(\mathbb F_4\), so its monomial is killed. Exactly three constant words survive. Relabeling variables, the restriction is
\[
D=\sum_{a=1}^{3}x_{1a}x_{2a}x_{3a}x_{4a}.
\]
Over the algebraic closure of the coefficient field, the common zero set of the first derivatives of \(D\) has codimension **six**: for each \(a\), at least two of its four coordinates must vanish, and the three sets of coordinates are disjoint. If \(D=A_1B_1+A_2B_2\) for homogeneous quadrics, the common zero set of those four quadrics would lie in that derivative zero set by the product rule. Yet it contains the origin and has codimension at most **four** by Krull’s height theorem. This contradiction rules out rank two for the restriction and hence for the original polynomial, in every characteristic.

For the asymptotic attack, index the family by \(q\), not \(k\), so its \(2kq\) variables are polynomially bounded. Valiant–Skyum–Berkowitz–Rackoff depth reduction and the formula-to-branching-program construction support the proposed \(q^{O(\log k)}\) upper bound under the small-circuit hypothesis. A useful intermediate measure is the minimum number of products **allowing a different balanced partition of the variable groups in each summand**. Projecting one product of degree-\(k\) forms to multidegree \((1,\ldots,1)\) gives at most \(\binom{2k}{k}\le q^2\) such products. Thus a sufficiently strong lower bound for this mixed-partition measure would transfer; a fixed flattening rank does not. The derivative-codimension argument above cannot suffice asymptotically: zeroing two whole groups already kills every first derivative, at codimension only \(2q\).

### 2. Borchardt: the row identity holds; joint extraction is the obstacle

There is a symbolic verification for every \(n\), including \(3\) and \(4\). Put \(w_i=z_i-a_i\) and \(u_{ij}=1/(a_i+b_j)\). Interpolate the unique degree-\(<n\) polynomial \(h_i\) with \(h_i(u_{ij})=X_{ij}/u_{ij}\). Since \([w_i^m](z_i+b_j)^{-1}=(-1)^m u_{ij}^{m+1}\), the functional
\[
L_i=\sum_{m=0}^{n-1}(-1)^m[T^m]h_i(T)\,[w_i^m]
\]
sends entry \(j\) to \(X_{ij}\). Applying the functionals to the permutation sum proves the claimed identity coefficientwise: each term has exactly one factor from each row. Borchardt’s identity therefore supplies a determinant quotient to which the functionals can be applied.

For \(t\) arbitrary rows there is an \(n^t\operatorname{poly}(n)\) circuit **without any jets**: expand along those rows over injections into the columns, then evaluate each remaining Cauchy permanent by Borchardt. The distinction from a polynomial bound uniform in \(t\) is substantive. Even the single mixed coefficient
\[
[w_1\cdots w_n]\prod_{j=1}^n\left(\sum_i X_{ij}w_i\right)
\]
is already the permanent. Baur–Strassen gives efficient simultaneous **first** derivatives, not this mixed coefficient. Bareiss condensation can share determinant minors, but I know no result showing it shares the required mixed coefficients at polynomial cost. Valiant’s permanent completeness over \(\mathbb Q\) makes that missing bound decisive.

### 3. Finite extensions: collapse transfers in both directions

The applicable construction is restriction of scalars. Choose a \(K\)-basis of \(L\) starting with \(1\), and take polynomial coordinates **coefficientwise**. Addition is componentwise; multiplication uses the basis structure constants and costs \(O(d^3)\) gates for all coordinates together, where \(d=[L:K]\). In the proposed \(\mathbb F_4\) example the product coordinates are \((ac+bd,\ ad+bc+bd)\) for inputs \((a,b),(c,d)\); this identity holds for formal polynomial coordinates. The important formalization detail is that coordinate extraction is **linear, not multiplicative**. It commutes with Boolean summation and substitution because the substituted scalars \(0,1\) belong to \(K\).

Consequently, collapse over \(K\) gives VP circuits for each coordinate of an \(L\)-VNP family; recombining with the fixed basis gives an \(L\)-VP circuit. Conversely, lift a \(K\)-VNP witness to \(L\), use collapse there, then simulate the resulting circuit over \(K\) and take its first coordinate. The degree \(d\) is fixed across the family, so the overhead preserves polynomial bounds. This reduces the **finite-field** counterexample search exactly to prime fields. It does not settle any prime field: in particular, permanent equals determinant in characteristic two, but the Hamiltonian-cycle polynomial remains VNP-complete there.
