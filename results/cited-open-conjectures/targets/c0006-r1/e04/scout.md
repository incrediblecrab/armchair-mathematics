**The ternary-word hypothesis at \((3,14)\) can be ruled out:** every 33-letter word in that construction contains a blue \(\mathrm{AP}_{14}\), balanced or not. This excludes the proposed family, not an upward counterexample in general. I don’t know a counterexample to Conjecture 4.13.

The useful literature lead is **forbidden \(0\)-\(1\) matrices**: Füredi and Hajnal, *Davenport–Schinzel theory of matrices* (1992), and Pach and Tardos, *Forbidden paths and cycles in ordered graphs and matrices* (2006). The following cut bound follows directly from the paper’s path definition; it gives a test for all three hypotheses.

Across a cut, list the \(m\) left vertices as rows in **increasing** order and the \(n\) right vertices as columns in **decreasing** order. A low-first blue \(\mathrm{AP}_\ell\) using \(r=\lceil\ell/2\rceil\) rows and \(s=\lfloor\ell/2\rfloor\) columns is a blue staircase stepping down, right, down, right. Avoiding it requires at least
\[
(m-r+1)(n-s+1)
\]
red cross edges when \(m\ge r,\ n\ge s\). To see this, if the staircase’s last step is right, erase the rightmost blue cell in each row and discard the now-empty last column. Any copy of the shorter staircase remaining could have been extended using an erased cell. For a down step, erase the bottommost blue cell in each column and discard the last row. Each peel erases at most as many blue cells as the area of the discarded strip. After \(r-1\) row peels and \(s-1\) column peels, the remaining rectangle must have no blue cell, proving the bound.

**\((3,14)\): the cut needs 110 red edges, but the word permits at most 109.** Split the word \(16\mid17\), with label counts \(a_i,b_i\) on the two sides, indexed modulo 3. If there is no blue \(\mathrm{AP}_{14}\), there is no blue \(K_{14}\). All suffix letters \(i\) form a blue clique with either all prefix letters \(i\) or all prefix letters \(i+1\). Hence \(b_i+\max(a_i,a_{i+1})\le13\). The exact count of red cross edges is \(\sum_i a_i b_{i+1}\). Its maximum under just these necessary conditions has this reproducible certificate:

```python
def triples(n):
    return [(x, y, n-x-y) for x in range(n+1) for y in range(n-x+1)]

I = range(3)
assert max(sum(a[i] * b[(i+1) % 3] for i in I)
           for a in triples(16) for b in triples(17)
           if all(b[i] + max(a[i], a[(i+1) % 3]) <= 13 for i in I)) == 109
```

The staircase bound requires \((16-6)(17-6)=110\). A classical family still worth distinguishing from this exclusion is the **Andrásfai graphs**: in the Cayley presentation on \(\mathbb Z_{3t-1}\) with differences \(1,4,\ldots,3t-2\), the natural order gives the periodic word rule, and every proposed word embeds as a subsequence for large enough \(t\). *Other vertex orders* of those triangle-free graphs are not excluded by the calculation.

**\((5,7)\): prune the joins before SAT.** McKay and Radziszowski’s *\(R(4,5)=25\)* (1995) is an ordinary-Ramsey precedent for gluing; it does not supply an ordered witness. Here the \(13\mid14\) cut needs at least \((13-3)(14-2)=120\) red edges. Form a conflict graph on the 182 cross edges, joining two whenever making both red closes a red \(\mathrm{MC}_5\) through the fixed halves. A matching of **63 conflict pairs** rejects that particular oriented join: at most \(182-63=119\) cross edges could be red. The matching itself is a short checkable certificate, with no claim about other joins.

**\((4,9)\): strengthen the unrestricted search without imposing a symmetry.** In addition to the proposed degree and opposite-arc constraints, avoidance requires at least **99** red edges across the \(13\mid14\) cut and **100** across the \(14\mid13\) cut. Both constraints hold in the *original* order; their different values reflect the fifth low vertex of the low-first \(\mathrm{AP}_9\). The same bound applies to any selected rows and columns separated by a cut. These are valid pruning inequalities, not an unrestricted UNSAT certificate.
