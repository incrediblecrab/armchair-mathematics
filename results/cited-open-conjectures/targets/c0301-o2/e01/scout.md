The rank-four collision is exactly **\(D_4\) triality** on the product side. That gives a family of candidate collisions, but it does not establish a symmetry of the admissible arrays. I have no certified counterexample. The following pre-2024 constructions give independent ways to test the three hypotheses.

1. **Rank four: Dynkin diagram automorphisms and Stanley’s chain polytopes.** Put \(x_i=\lambda_i+4-i+\tfrac12\). The twelve theta exponents are the evaluations \(x_i-x_j,x_i+x_j\) of the positive \(D_4\) roots. In the simple-root order \(x_1-x_2,x_2-x_3,x_3-x_4,x_3+x_4\), the two tuples give
   \[
   A:(3,1,1,2),\qquad B:(1,1,2,3).
   \]
   The central label stays \(1\), and the three outer labels cycle from \((3,1,2)\) to \((1,2,3)\). Triality permutes the positive roots, explaining the *unreduced* exponent collision for every \(k\ge2\). This also gives a search rule: permute the outer labels of any tuple and retain permutations that decode to a different nonnegative boundary at the same level. For an independent array count, Stanley’s *Two poset polytopes* (1986) gives the relevant transfer: on the reachability poset, compute \(h(v)=f(v)+\max_{u<v}h(u)\), with empty maximum zero. Include the fixed boundary frequencies in \(h\) but not in the partition weight. Admissibility is exactly \(\max h\le k\). I do not know a weight-preserving triality map for this poset model.

2. **Rank two: finite configuration sums and inverse Euler transforms.** The configuration sums of Andrews–Baxter–Forrester (1984) are a precedent for keeping boundary states separate in a finite path recurrence, not an identification with their model. Here there are just 28 states \((a,b)\) with \(a+b\le6\); one backward transfer gives all 28 boundary series by reading the entry \((k_0,k_2)\). For an independent product-recognition check, see Frank Garvan’s *A \(q\)-product tutorial for a \(q\)-series MAPLE package* (1999). If \(b_m=[q^m]qF'/F\), Möbius inversion gives the unique exponent \(e_m=m^{-1}\sum_{d\mid m}\mu(m/d)b_d\) in \(F=\prod_m(1-q^m)^{-e_m}\). The explicit formula predicts, with \(s=k_1+1\) and \(t=k_1+2k_2+2\),
   \[
   e_m=1+\mathbf1_{2\mid m}-2\mathbf1_{16\mid m}
       -\sum_{u\in(s,-s,t,-t)}\mathbf1_{m\equiv u\pmod{16}},
   \]
   counting residues **with multiplicity**, especially when \(t=8\). A mismatch with this expression tests the explicit formula; a mismatch between two extracted exponents \(e_m\) and \(e_{m+16}\) tests periodicity itself.

3. **Cap two: Glaisher’s partition bijection.** Apply the classical bijection separately in each colour: starting from parts not divisible by three, carry three equal parts of size \(i\) into one of size \(3i\) until every multiplicity is at most two. The key here is that tripling preserves parity, so the carry never enters a forbidden cell. Thus the independent-cap side has the particularly simple Euler exponents
   \[
   e_m=(n-1+\mathbf1_{2\mid m})\mathbf1_{3\nmid m}.
   \]
   This gives a product oracle of period six for **every** proposed rank, without theta expansion. To get both requested set-difference counts, count the intersection once by imposing the cap inside the admissibility recurrence, then subtract its coefficient from each total. Glaisher’s bijection explains the cap product; it does not pair either weight-six witness with an admissible array or prove equality of the totals.
