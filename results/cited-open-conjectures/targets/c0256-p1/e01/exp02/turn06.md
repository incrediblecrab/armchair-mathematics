REPORT:

**No counterexample exists in either proposed 96-cell family.** For \((H,D)=(4,24)\) and \((1,96)\), the maximum cube-free mask weight is exactly \(5N/8\) for every power of two \(N\ge8\). This rules out these constructions, not unrestricted counterexamples.

For \(N=HL\ge512\), write \(L=qD+p\). The cells split into \(Hp\) cells of weight \(q+1\) and \(H(D-p)\) cells of weight \(q\). These band sizes are 32 and 64, in alternating order. In each band of size \(K\), every projective cube of \(\mathbb Z_K\) lifts to an actual cube in \(\mathbb Z_N\), including triples with repeated generators. I checked the required carries by integer enumeration at \(N=512,1024\); from \(N=2048\) onward, the ten verified interior carry profiles cover both remainder classes. The exact unrestricted maxima at orders 32 and 64 were 20 and 40. Thus each band can select at most \(5/8\) of its cells, giving the weighted bound. At \(N=512\), for example, it is \(6\cdot20+5\cdot40=320\).

For smaller orders, the unrestricted maxima at \(N=4,8,16,32,64,128\) were \(2,5,10,20,40,80\). At \(N=256\), a mask of weight at least 161 would need 76–80 even elements by Proposition 2 and the order-128 bound. All five cases were SAT-infeasible for both proposed tilings. **Equality is attained** by selecting \(x\bmod8\in\{1,3,4,5,7\}\): zero of the 35 unordered generator triples with repetition have all seven subset sums selected modulo 8. Both tilings represent this set exactly.

The large-order band bound also held for \((2,48),(8,12),(16,6),(32,3)\). Of these additional tilings, only \((32,3)\) at \(N=256\) remained unresolved: its five cases timed out. No candidate exceeding \(5/8\) was found.
