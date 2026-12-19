REPORT:

**No counterexample among the 96 unfolded tops and their folded bottoms.** Of 3,776 comparable pairs \((x,w)\), 1,287 had \(q_w(x)=0\). Exactly two of those had a positive witness in \([x,w]\). In both, \(s_3x\) was the **only** literal upward \(J\)-maximal neighbor below \(w\), and it had defect one.

Both cases have a common description. Let \(m(v)\) expand the folded word \(v\) as in the question and append \(w_J=s_1s_5s_3s_6s_3\), with the rightmost generator acting first. Set \(x=m(ab\,u)\), \(w=m(bcdcbcab\,u)\), and \(z=m(cbcab\,u)\). These are the exact degrees:

| Suffix \(u\) | \(\ell(w)\) | \(d_w(x)\) | \(d_w(z)\) | \(d_w(s_3x)\) |
|---|---:|---:|---:|---:|
| empty | 17 | 17 | 18 | 18 |
| `cdbcabcab` | 31 | 31 | 32 | 32 |

In each case \(z=s_{\alpha_2+\alpha_3}s_{\alpha_3+\alpha_4}x\). The two reflections commute. Each factor alone sends \(x\) upward to a defect-one vertex below \(w\), but neither image is \(J\)-maximal. Thus both proposed halves really are blocked; the replacement \(s_3x\) is a different reflection.

For the seed \(w=m(cabcab)\), \(\ell(w)=15\), while \(m(e),s_2m(e),s_4m(e),s_2s_4m(e)\) all have degree 17: the bottom is already positive. More generally, all 23 positive folded split-detector incidences at folded zero bottoms, across 17 endpoint pairs, unfolded to **positive bottoms**. Neither of the two cases in the table inherited its split witness’s positivity from \(F_4\).

The search counted all 36 left reflections before testing maximality by right descents. It propagated positivity down Bruhat covers of the entire \(E_6\) ideal, including nonfixed vertices. The proposed unfolding mechanism is therefore exhausted for this family; the result supports §1.2 here, not in general.
