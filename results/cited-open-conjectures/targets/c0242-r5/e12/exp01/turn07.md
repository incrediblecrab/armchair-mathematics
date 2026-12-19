REPORT:

Every Boolean profile at \(n=8217\) of degree at most \(8213\) is constant. The exact modular exhaustion therefore establishes \(\Delta(8217)\le 3\). No counterexample was found.

The four necessary equations were \(\Delta_{\mathrm{fwd}}^{8214}F(t)=0\) for \(t=0,1,2,3\). After complementing to make \(F(0)=0\), the mod-37 progressions and mod-8209 equations left 16 endpoint assignments. The mod-2053 equations reduced these to one: both nine-bit endpoint blocks and \(F(4106),\ldots,F(4111)\) were zero. Joining all four equations modulo 4099 left six partial assignments; modulo 8191 only the zero assignment on the tested indices survived.

Further joins forced \(F(k)=F(8217-k)=0\) for 364 lower-half indices: \([0,224]\), \([1369,1372]\), \([2731,2757]\), and \([4001,4108]\). This left 3,745 possible indices for the first nonzero reflected pair. The initial strip search excluded 3,629; wider joins excluded another 106. For the last ten indices, \(2595\)–\(2604\), the mod-5591 join visited all \(2^{32}\) half-masks and retained 9,514 eligible assignments up to reflection. Testing all \(2^{20}\) ordered extensions of the strip modulo 5581 left **zero** compatible assignments. Reflection was used only to identify equivalent branches, not to assume palindromicity.

No complete nonconstant support survived to require an integer-moment check. With the earlier verifications and the prime argument supplied in the research log, this closes the gap through \(8223\); it does not settle the conjecture for all \(n\).
