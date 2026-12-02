REPORT:

**The two-arc hypothesis is ruled out for every dyadic \(q\ge4\).** The exact minimum of the indexed count \(N_{3q}(S)\) over the proposed family is **1**, not 0. This family therefore gives no counterexample to the conjecture; the computation does not settle it for other sequences.

The minimum is attained for every \(q\): put each of the \(2q\) basis vectors once in layer 0, add \(q-1\) binary zeros there, and make all \(3q\) terms of layer 1 binary zeros. A zero sum cannot use a basis vector, since its coordinate would be uncancelled. The number selected from layer 0 must be a multiple of \(q\), but only \(q-1\) fillers are available. Thus the **unique** qualifying subsequence is the entire indexed layer 1.

**Exact search.** For \(q=4,8,16,32,64\), respectively, the transfer calculation tested \(2{,}106,\ 4{,}565,\ 9{,}587,\ 19{,}527,\ 39{,}511\) feasible parameter cases; none had count zero. For the proposed near-obstruction with one copy of each basis vector in *both* layers and fillers \((q-1,q)\), the three split counts were \((0,70,0)\) at \(q=4\) and \((0,12870,0)\) at \(q=8\).

**Why the exclusion extends to all dyadic \(q\).** Let \(h\le q\) be the shorter arc length. If the two arc types use \(U_c,V_c\) nonfillers per site in layer \(c\), set
\[
C_c(q,h)=3q-hU_c-(2q-h)V_c.
\]
The fillers are \(C_0-1,C_1\). Since \(U_c,V_c\in\{0,\ldots,4\}\), neither capacity changes sign between consecutive slopes
\[
h/q=0,\ 1/4,\ 1/3,\ 1/2,\ 2/3,\ 3/4,\ 1.
\]
Adjacent primitive rays have determinant one. Thus each feasible integer pair \((q,h)\) is a positive integer combination of one ray or two adjacent rays. Reducing each positive coefficient to its representative in \(\{1,2,3,4\}\) leaves a feasible **seed** with \(4\mid q_{\rm seed}\); the remainder consists of increments equal to four times individual rays. Only the seed takes the one-term layer-0 deficit.

The finite transfer check covered **23,801 feasible (ray set, seed, ordered arc types) cases, with zero unresolved**. In each case it found a common split \(j\in\{1,2,3\}\) for the seed and its increments, selecting \(((3-j)q,jq)\) terms at the respective scale. It also checked that the paths could be joined: either all arcs looped at one common parity state, or the seed path visited both states in each arc and each increment arc was a loop at one of them. Inserting a loop at a matching state preserves every binary parity constraint. The fillers and split counts add, so repeating the increments certifies \(N_{3q}(S)>0\) for the full family.
