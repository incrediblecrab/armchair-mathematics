REPORT:

**The 84 bound is sharp.** No 85-member family on \([8]\) has both VC-dimension at most 3 and no strict three-member inclusion chain. This closes the seven-bulk-coordinate search at \((n,d)=(15,6)\): its exact maximum is \(5{,}005=\binom{15}{6}\). It does not settle the unrestricted conjecture.

The size-85 exclusion has a short certificate. Split at any coordinate \(i\). Let \(U_i\) be the projection onto the other seven coordinates, and let \(D_i\) consist of projections for which both endpoints are selected. Then \(85=|U_i|+|D_i|\). Sauer gives \(|U_i|\le64\). The family \(D_i\) is an antichain, since two comparable duplicated projections would give a strict triple. It has VC-dimension at most 2, since any probe it shatters extends by \(i\).

For every three-point antichain \(C\), enumeration gave \(3|C|\le3\mathbf1_{C\ne\varnothing}+2h_1(C)\), with equality only for an empty family, a singleton family, or a full layer. Slice \(D_i\) on any three coordinates. By Sauer, at most 11 outside patterns give nonempty slices, and at most 5 give slices shattering each specified singleton. Thus \(|D_i|\le11+(2/3)(3\cdot5)=21\). Size 85 forces equality for **every** split and every choice of three slice coordinates.

The 21 radius-one balls centered at members of \(D_i\) cannot be disjoint in the seven-cube (\(21\cdot8>128\)). Thus the antichain contains a pair differing by a swap. Starting from one such pair at each possible rank, the three-point equality rule forced the entire rank layer, of size \(7,21,35,35,21,7\), respectively. No other member can coexist with a full layer in an antichain. Hence every \(D_i\) is the full rank-2 or rank-5 layer.

Of the \(2^8=256\) assignments of those ranks to coordinates, **254 already force a strict triple**. The other two force precisely ranks \(2,3\) or ranks \(5,6\) on \([8]\). Each has 84 members, and each of its 172 possible additions creates a strict triple. Both attain the bound: on every one of the 70 four-probes \(P\), the former misses exactly \(P\), and the latter misses exactly \(\varnothing\). The three missing-trace root CNFs and their combinatorial certificates were retained in `eight-tag-cert-5r_tnqa6.zip`.

For the expanded family, the resulting band bounds are \((247,219,162,84)\), giving \(247+6(219)+14(162)+14(84)=5{,}005\). The full six-layer attains all four simultaneously. **This template cannot yield a counterexample.**
