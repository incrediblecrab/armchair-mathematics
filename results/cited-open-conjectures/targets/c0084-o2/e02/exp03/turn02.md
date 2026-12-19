REPORT:

No counterexample occurs among the **526 common upper bounds** of the two seeds in affine \(B_3\) with \(J=\varnothing\) and \(\ell(w)\le14\). Across 250,180 pairs \((x,w)\), exactly **1,252** had \(q_w(x)=0\) with positive defect somewhere above \(x\). Every one of those 1,252 had a **Bruhat cover** of positive defect. No length jump was needed to detect one.

The common-top counts at lengths \(10,11,12,13,14\) were respectively \(2,22,79,166,257\), with none shorter. Each seed had degrees \(8,9\) at \(e,b\), but at the proposed length-11 top `cadbcadbcad` those degrees became \(15,17\): the bottom was already positive. Degrees were recomputed in each full subword interval using all single-letter deletions of reduced words, retaining nonreduced deletion products to include reflection edges that skip ranks.

Of **991,979** diamonds with a positive top \(z\) supported on both `a` and `d`, 4,710 had a zero-defect bottom \(x\), and **146** also had two zero-defect middle vertices. All 146 failed the lookup hypothesis at a cover *outside* the diamond.

For an explicit example, take \(w=\)`bdcbcabdbcaba`, \(x=\)`cabdc`, \(z=\)`cbcabdc`. Positions \(3,4,5,6,7\) of \(z\) spell \(x\); positions \(3,4,5,6,7,8,10\) of \(w\) spell \(z\). The degrees at \(x,z\) are \(13,14\), and both diamond middles, `bcabdc` and `cabdca`, have degree 13. The full upward neighbor list of \(x\) is:

| Length jump | Degree 13 | Degree 14 |
|---|---|---|
| 1 | `bcabdc`, `cabdca`, `cabdcb` | `cabdbc` |
| 3 | `cabdcaba`, `cabdabca`, `dbcabdbc` | `cbcabdca` |

Thus the proposed diamond mechanism does occur, but it does not hide positive defect from all neighbors. The joined-seed hypothesis is ruled out through length 14; the bounded evidence favors the lookup implication without settling it in general.
