REPORT:

**An upward counterexample at \((8,5)\) is ruled out:** \(R_{\mathrm{ord}}(\mathrm{MC}_8,\mathrm{AP}_5)\le 30\). The blue band \(ij\) with \(j-i\le3\) avoided \(\mathrm{AP}_5\) but left exactly nine red \(\mathrm{MC}_8\) copies. The unrestricted search proved that no colouring on 30 vertices makes both counts zero.

The row cuts exclude no avoiding colouring: take \(t_i\) to be the last blue column where \(i\) is not the smallest blue left neighbour, or \(i\) if none exists. An earlier blue column where \(i\) is not the largest would give exactly the forbidden traversal \(a,e,i,d,c\). The minimum blue degree of five is also necessary: in circular order after any vertex, a seven-vertex red path among its red neighbours would close to a red \(\mathrm{MC}_8\). The red neighbours therefore split by path-ending rank into at most six blue cliques of size at most four, giving red degree at most 24.

**Exact certificate:** the unrestricted CNF had 7,352 variables and 35,819 clauses. An independent reverse-unit-propagation check verified 969 cycle clauses and 63,930 solver additions through the empty clause. The addition-only trace SHA-256 was `da32aa38cbfef1c35d3a9deb7474b679b86ee7ab5ede9fede5fb9954c5fe43a4`. This supports the conjectured upper bound at this parameter; it does not establish equality, since the search did not test for an avoiding colouring on 29 vertices.
