REPORT:

No counterexample occurs in either **full diameter slice**. The unique minimum-gap tree up to isomorphism has the same construction at both orders: start with the path \(v_0,\ldots,v_d\), attach four new leaves at each of \(v_1\) and \(v_{d-1}\), and attach one new leaf at \(v_9\). Call this tree \(T_d\).

| Order \(n\) | Diameter \(d\) | Unmarked trees tested | Best same-order comet \(C\) | Certified interval for \(g(T_d)/g(C)\) |
|---:|---:|---:|---|---|
| 27 | 17 | 5,683,519 | \(C(5,17)\) | \((4198685966/1509949474,\;4198685970/1509949470)\), about **2.78** |
| 28 | 18 | 8,376,928 | \(C(6,16)\) | \((2058829374/691752906,\;2058829378/691752902)\), about **2.98** |

**Exact certificate.** Set \(D=2^{46}\). In every row below, the counts of adjacency eigenvalues strictly above \(a/D,(a+2)/D,b/D,(b+2)/D\), respectively, are \((1,0,2,1)\). These inertia counts isolate the two largest eigenvalues and give the strict gap intervals shown.

| Tree | \(a\) | \(b\) | Interval for \(Dg\) |
|---|---:|---:|---|
| \(T_{17}\) | 175924645386581 | 175920446700613 | \((4198685966,4198685970)\) |
| \(C(5,17)\) | 175922615332315 | 175921105382843 | \((1509949470,1509949474)\) |
| \(T_{18}\) | 175923164212219 | 175921105382843 | \((2058829374,2058829378)\) |
| \(C(6,16)\) | 188819500429097 | 188818808676193 | \((691752902,691752906)\) |

The census used the unique center edge at diameter 17 and the unique center vertex at diameter 18, enumerating unordered rooted branches rather than marked diametral paths. Exact dyadic inertia certified that every other tree in the respective slices has gap greater than \(1/16384\) and \(1/32768\). Every legal comet parameter, including \(k=0\), was checked: all other comets have \(Dg>1546806530\) at order 27 and \(Dg>754974724\) at order 28.

The optimal comet switches from five to six leaves per hub, but even the best intermediate-diameter tree loses by a factor greater than \(2.78\) at both orders. This excludes the proposed counterexample mechanism at these orders, not counterexamples at other diameters.
