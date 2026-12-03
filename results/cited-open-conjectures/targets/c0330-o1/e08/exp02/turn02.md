REPORT:
**No counterexample exists in the specified \(8+8\) join family.** Of the 12,346 unlabeled eight-vertex graphs, 10,838 had no universal vertex and at most 18 edges. They yielded **1,088,814** unordered factor pairs with \(e(X)+e(Y)\le18\), including equal factors. Every join was \(K_6\vee P_5\)-free, but **none was saturated**.

The test split the six centers and five path positions between the factors, requiring every target edge internal to each factor but allowing extra edges. All cross edges exist by construction, so this is an exact subgraph test. Repeating it after each missing-edge addition showed that no join with at most 81 edges admitted even one successful repair. At 82 edges, only **9 of 472,620** pairs admitted any repair.

The closest pair was \(X=P_4\cup4K_1\) and \(Y=K_6\cup2K_1\). A direct check on the 16-vertex join confirmed that exactly **8 of its 38 missing edges** create the target: each joins one of the four isolates in \(X\) to one of the two path endpoints. The resulting \(P_5\) uses the \(K_6\) in \(Y\) as its centers. The other 30 additions fail.

Since \(\operatorname{sat}(10,P_5)=8\), the conjectured value is \(15+60+8=83\). The enumeration rules out this family below 83; it does not establish the lower bound for other hosts.
