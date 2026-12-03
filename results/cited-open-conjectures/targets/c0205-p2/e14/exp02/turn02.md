REPORT:

Both specified order-15 branches are excluded. Each requires at least **8 units of unused endpoint capacity**, but the two branches have only **6** and **7**, respectively. The test allowed low vertices on both shores of every witness rectangle.

| \((r,s,p,\ell,h)\) | Unprotected edges | Available capacity | Leaf configurations at waste \(0,1,2\), respectively |
|---|---:|---:|---:|
| \((8,8,1,3,15)\) | 14 | \(16\cdot10-14\cdot11=6\) | \(0,0,261\) |
| \((7,8,0,5,13)\) | 13 | \(15\cdot10-13\cdot11=7\) | \(0,0,330\) |

Each unprotected edge needs a sole-entry rectangle \(U\times W\) with \(|U|+|W|=13\). It uses \((|U|-1)+(|W|-1)=11\) zero incidences across its endpoints. Uses at a shared endpoint are disjoint, and each high endpoint has at most ten zeros. Thus a tree on \(v\) vertices satisfies \(11(v-1)\le10v\), so \(v\le11\). Each forest has exactly two components; neither can be an isolate. Together they have at least four leaves.

For a row leaf with waste \(w=10-(|W|-1)\), the other \(1+w\) rows of \(U\) must have their entire supports in the \(4+w\) columns outside \(W\). At most \(p+w\) of those columns are high. At \(w=0\), no filler fits: expansion forces each low filler to have at least \(p+1\) high neighbors in these tuples, and a high filler needs five columns. At \(w=1\), two low fillers would require at least \(2(3-p)>\ell\) low-low entries. A high filler occupies all five columns and shares an unprotected high entry with the other filler: a low filler meets at least \(p+1\) high columns, while two high fillers have identical supports and each has an unprotected edge. Such a shared entry cannot be critical: in its purported rectangle, adding the contained row and dropping the shared column gives a forbidden empty rectangle of size sum 13. The column-leaf test is the transpose. Hence every leaf costs at least two.

For the second tuple, **0 of 1,046** heavy forests up to shore-preserving relabeling survived this test. No common-completion or mixed-matching search was needed. Neither branch yields a counterexample; the other three order-15 tuples remain untested here, so the conditional order bound does **not** rise to 16.
