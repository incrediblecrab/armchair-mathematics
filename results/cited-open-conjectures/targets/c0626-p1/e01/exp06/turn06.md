REPORT:

**No counterexample exists in the proposed family for any power of two \(q\ge4\).** With \(n=2q\) and the four prescribed binary pairs, the largest sequence avoiding a \(3n\)-term zero sum has length exactly \(6n-2\). Since \(D(G)=1+(n-1)+4(q-1)+4=3n\), a counterexample needs length \(6n-1\). This rules out the construction, not the conjecture.

At \(q=4\), the length-46 control had exact indexed count \(N_{24}=0\). At length 47, **all 48,851 capacity tables without an 8-term zero sum** had a 24-term zero sum in every one of the ten cases \(j=1,2\), \(z=0,\ldots,4\). The minimum indexed count among those tables was **13,473,168**, attained by two tables. Tables containing an 8-term zero sum cannot escape either: after removing it, apply \(D(G\oplus C_n)=4n-1\) to \(4n-1\) terms marked by length. This gives a zero sum of length \(n,2n\), or \(3n\); if it gives \(n\), remove it and repeat. At target length, all outcomes produce a \(3n\)-term zero sum.

The extension to larger dyadic \(q\) used two obstructions involving only ordinary terms: a pure \(n\)-term zero sum or a \(3n\)-term zero sum with \(z=0\). Let \(T_q\) denote any table with diagonal capacity zero and, independently on each side, five other capacities all \(q-1\) except one \(2q-1\). Exact residue enumeration at \(q=4\) gave:

| Ordinary capacity total | Tables avoiding both obstructions |
|---:|---|
| 39 | None |
| 38 | Exactly the 25 tables \(T_4\) |
| 37 | Exactly the 250 one-copy deletions from those tables |

For the induction, put \(Q=2q\). Rounding each capacity down after halving a table of total at least \(12Q-11\) gives total at least \(12q-11\). Either obstruction lifts by doubling its selected counts. Thus an obstruction-free table must lie below some \(T_Q\) enlarged by one copy of each diagonal. This enlarged table has total \(12Q-8\), so at most three copies were deleted. If a diagonal remains, one can delete down to exactly three deletions while retaining it. All **8,250** such cases had a \(z=0\) witness: the computation verified counts at \(Q=4\) and an increment with the same layer \(j\) and coordinate carries, so adding \(Q-4\) increments gives an exact witness at every \(Q\ge4\). Hence every surviving table lies below \(T_Q\), whose total \(12Q-10\) is one short of the required \(12Q-9\).

The one-short bound is attained at every dyadic \(q\): use \((n-1,q-1,q-1,q-1,q-1,0)\) on both sides. Axis cancellation forces equal selected multiplicities on corresponding axes, and whole binary pairs contribute equally to both sides. The high and low counts therefore differ by at most \(n-1\), whereas a \(3n\)-term zero sum requires an absolute difference of at least \(n\).
