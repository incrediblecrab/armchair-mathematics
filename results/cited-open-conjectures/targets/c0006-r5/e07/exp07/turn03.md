REPORT:

**The seven-clique hypothesis is ruled out at \((6,6)\).** Both proposed profiles were UNSAT, as were all **1,520** ordered compositions of 28 into seven positive parts of size at most five. Whenever the short red edges contain a path through all seven blocks, the prescribed colouring contains a blue \(\mathrm{AP}_6\).

The search allowed every gap-one and gap-two edge to vary. A red increasing five-edge path uses six distinct blocks, so every step has gap one or two. Its closing edge is therefore blue by the Boolean \(A^5\) rule, excluding red \(\mathrm{MC}_6\). The blue test forbade exactly the pattern \(af,bf,be,ce,cd\) on \(a<b<c<d<e<f\).

An independent encoding covered all profiles in one formula with **2,251 variables and 14,805 clauses**. Its UNSAT certificate was checked by unit propagation through **96,343 clause additions**, ending in the empty clause. Thus no counterexample exists in this family; the unrestricted conjectured value \(R_{\mathrm{ord}}(\mathrm{MC}_6,\mathrm{AP}_6)=28\) remains undecided.
