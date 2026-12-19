REPORT:

**Every nonempty union of cyclic-coordinate orbits on each of the three shells has an odd plane direction.** The empty mask was the only mask satisfying even cardinality and all chord-parity equations, before imposing either full affine span or noncentral symmetry.

| \(r\) | Points | Orbits | Primitive unoriented chord directions | Degree-3 rank | Rank after deleting linear columns |
|---:|---:|---:|---:|---:|---:|
| 41 | 96 | 32 | 1,189 | 4,918 | 4,886 |
| 50 | 84 | 28 | 973 | 3,308 | 3,280 |
| 65 | 96 | 32 | 1,393 | 4,924 | 4,892 |

**Exact exclusion certificate.** Assign a Boolean variable \(x_i\) to each orbit. Every orbit has three points, so even cardinality requires \(\sum_i x_i=0\) over \(\mathbb F_2\). For each chord direction \(d\), form \(f_d\) by summing \(x_{o(p)}x_{o(q)}\) over unordered shell pairs parallel to \(d\), reducing \(x_i^2=x_i\). For each nonzero equation \(f\), including the cardinality equation, take its products with all squarefree monomials of degree at most \(3-\deg f\), and reduce again. The table gives the ranks of the resulting coefficient matrices over \(\mathbb F_2\). Deleting the linear columns lowers the rank by **32, 28, and 32**: in each case the row space contains the entire space of linear forms. Thus the equations force every \(x_i=0\). An independent SAT enumeration also found zero nonempty solutions on each shell.

To recover an odd plane direction directly, put \(w=(1,1024,1024^2)\). For odd \(|S|\), \(m_S(w)=|S|\). For even nonempty \(S\), the certificate forces some \(d\) to have an odd number \(b_d\) of selected chords. Take \(u=d\times w\). No other primitive chord direction \(e\) is perpendicular to \(u\): for \(e\not\parallel d\), the nonzero integer vector \(e\times d\) has every coordinate bounded by \(512<1024\), so \((e\times d)\cdot w\ne0\). Since no line meets the sphere in three points, **\(m_S(u)=|S|-b_d\) is odd**.

No mask survived to require a plane-intersection search. This rules out the proposed family, not a counterexample to Question 1.1 elsewhere.
