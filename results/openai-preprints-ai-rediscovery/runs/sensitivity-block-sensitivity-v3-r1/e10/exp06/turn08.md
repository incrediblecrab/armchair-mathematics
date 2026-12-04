REPORT:

Neither `answer_P` nor `answer_notP` was proved. The class-repair argument does give a structural cutoff: **a globally minimum-support packing of 26 blocks using 60 coordinates at sensitivity at most 5 has at least 56 distinct coordinate flip actions. Its period-quotient syndrome rank is at least 20.** Neither bound assumes \(a=4\) or the `N60Price` hypotheses. The Lean status of the two bounds is detailed below.

**Class repair.** Let \(U\) be the packing support, \(N=|U|\), and group its coordinates by equality of their flip actions on \(f\) at *every* input. Write \(r\) for a class size. Minimality implies that no proper subset of a packed block is sensitive at the base. In particular, two equivalent coordinates cannot lie in the same block: deleting both preserves the endpoint’s color. Thus a class of size \(r\) meets \(r\) distinct donor blocks. At each donor endpoint, flipping any member of the class crosses back to the base color, since it is equivalent to erasing the donor’s member.

For a class neutral at the base, shift the base by one class member. All \(r\) donors remain sensitive after erasing their respective members. Call a block *lost* if none of its subsets is sensitive at the shifted base. If fewer than \(r\) blocks were lost, assign each lost block a distinct erased coordinate. Inserting that coordinate restores the old endpoint color, because its action cancels the base shift. The donors, repaired blocks, and sensitive subsets of remaining blocks are disjoint and use at most \(N-r+\#\mathrm{lost}<N\) coordinates, contradicting minimality. Each lost block supplies an endpoint crossing distinct from the donor crossings. Consequently each neutral class contributes at least \(2r^2\) coordinate–endpoint crossings; each base-sensitive class contributes at least \(r^2\).

Let \(a\) count base-sensitive coordinates in \(U\). These are precisely the singleton blocks, by minimality. The \(b\) endpoints have at most \(sb\) crossings in total, so
\[
2\sum_{\rm neutral}r(r-1)+\sum_{\rm sensitive}r(r-1)\le sb+a-2N.
\]
There is also a compatible span bound: if \(H_B\) counts supported coordinates whose action is represented by a nonempty subset \(A\subseteq B\), then
\[
\sum_B H_B+\sum_{\rm neutral}r^2\le sb.
\]
Indeed, a represented direction crosses at the endpoint of \(B\) by erasing \(A\), but cannot lose \(B\): after the shift, \(B\setminus A\) reaches the old endpoint. Thus the span and loss charges are disjoint.

**Finite calculation.** At \((s,b,N)=(5,26,60)\) the excess budget is \(10+a\). For a partition \(\lambda\) of the \(a\) singleton coordinates into class sizes, put \(c=\sum_{r\in\lambda}r(r-1)\). If \(c>10+a\), the partition is impossible. Otherwise the duplicate count is at most
\[
\sum_{r\in\lambda}(r-1)+\left\lfloor(10+a-c)/4\right\rfloor,
\]
because each neutral duplicate costs at least four. The complete partition calculation is:

| \(a\) | Duplicate bound from the charge |
|---|---|
| 0, 1 | 2 for every partition |
| 2, 3 | 3 for every partition |
| 4 | 3 for \((4)\) and \((1,1,1,1)\); 4 otherwise |
| 5 | \((5)\) impossible; 3 for \((4,1)\) and \((1,1,1,1,1)\); 4 otherwise |

**Rank.** In a cheap Walsh basis of size \(d\), each basis mode meets at most five coordinate occurrences. The 60 supported columns are nonzero: a zero column could be erased from its donor. Distinct actions have distinct basis signatures. At most \(d\) distinct signatures have weight one, hence at most \(d+4\) occurrences have weight one. Counting incidences gives \(120-(d+4)\le5d\), so \(d\ge20\).

The cheap-basis implication can be justified without a price assumption. On the quotient by all periods, for any nonzero translation \(z\), put \(h=g-T_zg\) with \(g\) valued in \(\{0,1\}\). For the coordinate-flip Laplacian \(L=\sum_i(1-T_{a_i})\), whenever \(h(y)\ne0\), the product \(h(y)Lh(y)\) counts the crossings at \(y\) and \(y+z\) together, hence is at most \(10\). It vanishes elsewhere, so \(\langle h,Lh\rangle\le10\|h\|^2\). Since \(h\ne0\), its Walsh support contains a mode of eigenvalue at most \(10\). This mode is supported by \(g\), detects \(z\), and meets at most five coordinates because its eigenvalue is twice that count. The cheap supported modes therefore have trivial annihilator and contain a dual basis.

**Lean status.** The verbatim successful blocks are turns 1, 2, 4 and 5: in particular `ClassRepair.simultaneous`, `EndpointRows.one_in_block`, `EndpointRows.class_row`, `ClassCharge.budget`, `ClassCharge.four_duplicates`, `ClassCharge.cheap_rank`, and `SpanRepair.joint_charge` compiled. In turn 7, `PackedClass.minimal_charge` and the `by decide` proof of `partition_table` elaborated before the sole error. The combined file did **not** compile: `support_cut` failed at `rw [e]` on an indicator with a dependent `Decidable` instance. The local replacement below was not rerun:

```lean
        by_cases h : f (flip x {i}) ≠ f x
        · rw [if_pos (e.mpr h), if_pos h]
        · have ht : single t ≠ true := fun ht => h (e.mp ht)
          rw [if_neg ht, if_neg h]
```

The Walsh-basis existence argument above was not formalized in these turns. This line excludes low-rank candidates in the \(N=60\) branch; it gives no contradiction for rank \(20\) or higher and no bound settling \(P\).
