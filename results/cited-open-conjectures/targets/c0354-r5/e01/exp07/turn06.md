REPORT:

**No counterexample was found.** For private sizes \(x\ge p,\ y\ge q\) of the prescribed parities, the exact computation rules out **every pair of depth-one trades**, regardless of shared block sizes. Deeper trades also look unpromising, but the search does not rule them out in general.

In the prescribed sweep \(t=2,4,\ldots,16\), a maximizing seed pair was always \((1,t/2+1,0)\), \((1,0,t/2+2)\): the two trades did best using **disjoint** blocks. Even these maxima fell strictly below the optimal product. At \(t=2,n=13\), the maximum was \(924\), falling to \(852\) when both seeds had to use both blocks, versus \(2^{13}B_{13}=968\).

The wider search covered **104,832 parameter choices and 381,390,562 seed pairs**, comparing integer family sizes against the Katona optimum over all product splits. The closest case in which both seeds used both blocks had \(p=q=2,\ x=y=66,\ (u,v)=(3,4)\), with seeds \((1,1,3)\) and \((1,3,4)\). Its minimum intersection and minimum common omissions were both exactly \(2\), but its cardinality was strictly short:
\[
|\mathcal F|=141952879819085777740161445797815874630752
<142469108652830210779517447706257982567536=2^{139}B_{139}.
\]

The depth-one exclusion extends beyond that grid. Writing \(r=(m-t)/2\) and \(E=2^{-m}[\binom m{r+1}-\binom m r]\), a seed of probability \(a\le1/2\) gains exactly \(aE\) in its marginal measure. Adding eight private coordinates instead gains at least \(65E/128>E/2\). Thus when \(u+v\ge16\), a disjoint allocation dominates both marginals, whose product bounds the joint measure by Harris. For \(u+v\le15\), the exact allocation and overlap check ruled out all **16,440** unordered seed pairs.

For pairs with at least one deeper trade, the uniform certificate ruled out **1,133,832 of 1,217,813** seed pairs through \(u+v=21\). The other **83,981** are unresolved by that bound, not observed wins.
