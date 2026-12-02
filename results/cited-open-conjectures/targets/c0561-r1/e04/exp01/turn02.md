REPORT:
The three-labeled-block hypothesis is false. The exact maximum with \(\operatorname{VCdim}\le 7\) is **31,824**. Every count-vector antichain of greater weight shatters an eight-set of at least one of the ordered shapes \((2,3,3)\), \((3,2,3)\), or \((3,3,2)\).

I computed exact maximum-weight antichains by integer max-flow on the 343 count vectors, with weight \(\prod_i\binom6{v_i}\). To make trace \(t\) missing on shape \(s\), a branch deleted exactly the vectors satisfying \(t_i\le v_i\le t_i+6-s_i\) for every \(i\). Branching over all such \(t\) covers every family that does not shatter that shape.

The unrestricted width was **48,620**. Only 6 of the 48 missing-trace choices for \((2,3,3)\) left width above 31,824, giving three cases up to symmetry. After the second shape, only one distinct case remained above the bound. After the third, none did; the largest terminal width was exactly **31,824**. The search computed 182 distinct host widths.

The bound is attained by taking all vectors with \(v_1+v_2+v_3=7\). This is the complete seven-layer, of size \(\binom{18}{7}=31,824\), and the full trace is missing on every eight-set. Thus distinguishing the blocks yields no counterexample to Conjecture 1.1; the unrestricted conjecture remains unresolved.
