**I do not know a proof of `answer_P` or `answer_notP`.** From memory, Huang’s theorem gives \(\deg_{\mathbb R}(f)\le s(f)^2\), and Nisan–Szegedy give \(\mathrm{bs}(f)=O(\deg_{\mathbb R}(f)^2)\). Together these give a quartic bound, not a quadratic one. Rubinstein constructed a quadratic separation; Ambainis and Sun obtained \(\mathrm{bs}(f)=(2/3)s(f)^2-O(s(f))\) along a family. I do not know a superquadratic construction. The deductions below are informal, not Lean-verified. One rules out the entire proposed rank-four search.

**Stars and squares.** A useful established tool is Simon’s cube lemma: a nonempty subset of a cube with at most \(t\) outgoing edges at each of its vertices has density at least \(2^{-t}\). Apply it to the set \(D_i\) of crossing \(i\)-edges, viewed as vertices of the cube on the other coordinates. If a crossing \(i\)-edge has a noncrossing parallel neighbor, their square uses one more crossing at one of the original edge’s endpoints. Those endpoints have a combined budget of \(2(k-1)\) remaining crossings. Thus every relevant coordinate has influence at least \(2^{-2(k-1)}\).

This gives a degree-independent proof of the \((k,m)=(2,5)\) obstruction. Shrink the five blocks to minimal ones and restrict to their union. Every retained coordinate is relevant, and at most two blocks are singletons, so the number \(N\) of retained coordinates is at least eight. Each has influence at least \(1/4\). Average sensitivity is therefore at least two; the cap forces sensitivity **exactly two everywhere**. The sign function is then a cube-adjacency eigenfunction of eigenvalue \(N-4\), so its Walsh expansion is supported on level two. Every relevant coordinate derivative is consequently a nonzero linear form in the other signs, nonzero on at least half the cube. This gives average sensitivity at least \(N/2\ge4\), a contradiction. This argument does **not** show that the proposed local-marginal LP detects the obstruction.

For the feasible \((2,3)\) control, an explicit sign function is
\[
q(a,b,c,d)=\tfrac12(ab+bc+cd-da),\qquad a,b,c,d\in\{-1,1\}.
\]
It is sign-valued and homogeneous of Walsh degree two, hence has sensitivity two everywhere. At the all-plus input, \(\{b\},\{c\},\{a,d\}\) are disjoint sensitive blocks. Pad the singleton rows with unused coordinates if equal row lengths are required.

**Binary degree.** The relevant established fact is the minimum-distance bound for binary Reed–Muller codes: a nonzero multilinear polynomial of degree at most \(e\) over \(\mathbb F_2\) is nonzero on at least a \(2^{-e}\) fraction of inputs. On the minimal-block restriction, every relevant derivative is nonzero and has degree at most \(d-1\), where \(d=\deg_{\mathbb F_2}(f)\ge1\). Summing influences gives exactly
\[
2m-k\ \le\ N\ \le\ 2^{d-1}k.
\]
Thus for cubics \(m\le 5k/2\le k^2\) when \(k\ge3\). The square argument handles \(k=2\); for \(k=1\) it says any crossing direction crosses everywhere, leaving no budget for another relevant direction. This establishes the proposed cubic partial result informally. Kenyon–Kutin’s theorem on \(\ell\)-block sensitivity is also relevant: blocks of size at most fixed \(\ell\) give \(O_\ell(s^\ell)\). It does not give a uniform quadratic bound when block size grows.

**Syndrome search: rank four is impossible, and rank five requires degree exactly four.** For \(k=3,m=10\), the restriction above has \(N\ge17\) and binary degree at least four. Write it as \(g(Hx)\), taking \(H\) of full row rank \(r\) with no zero columns. Suppose \(g\) has odd truth-table weight. For every nonzero character \(\alpha\), the unnormalized Walsh coefficient of its sign function is
\[
-2\sum_{z:g(z)=1}(-1)^{\alpha\cdot z}\ne0,
\]
because the sum has odd length. Pullback by \(H\) therefore puts every nonzero word \(H^\top\alpha\) in the Walsh support. Huang’s theorem bounds every such word’s weight by \(3^2=9\).

Now sum those weights over all \(\alpha\). Each column is nonzero, so the sum is \(2^{r-1}N\). But at least half the words have even weight, hence weight at most eight, and the zero word contributes zero. Consequently
\[
2^{r-1}N\ \le\ 9\cdot2^{r-1}+8(2^{r-1}-1)\ <\ 17\cdot2^{r-1},
\]
contradicting \(N\ge17\). On \(r\) bits, degree \(r\) is equivalent to odd truth-table weight. Rank four is thus excluded altogether; at rank five only even-weight, degree-four labelings remain. I have neither a model nor an exclusion for that remaining case.
