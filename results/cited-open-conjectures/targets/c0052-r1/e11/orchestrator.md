{
  "action": "extremes",
  "reason": "The evidence favors the conjecture. Two independently large consecutive blocks are worth a symbolic test: a finite grid can miss a failure when one multiplicity grows much faster than the other. Fixing the distance from the top row makes that test tractable.",
  "hypothesis": {
    "idea": "For M=(a,b), the rows with fixed h=ceil((a+b)/2)−i remain real-rooted uniformly in both multiplicities. Test h=6,…,10, including the unequal-growth regimes.",
    "why": "In the slot grammar, h counts x→yz splits. Each split starts two chains, initially y and z; each subsequent non-x split switches one chain’s color. Let R(u) count configurations by the number k of pairs with odd total chain length. Swapping the two chains at each such pair gives the exact identity P_i(t)=t^((n−i)/2)R((1+t)/(2√t)), n=floor((a+b)/2). Thus, writing R(u)=u^δ B(u²) with δ its degree parity, it suffices to test B for nonpositive real zeros. Its degree is at most floor(h/2), independently of a and b.",
    "compute": "Use D0(v)=(1+v²+2uv)/(1−v²)² and D1(v)=(u(1+v²)+2v)/(1−v²)² for an initially even or odd pair. From a state with A free x slots, j pairs and k odd pairs, the contribution of a block of size r with s new x splits is [z^s v^(r−s)] W^A D0(vW)^(j−k) D1(vW)^k, where W=1+z D0(vW). Start at (1,0,0); check the transfer against direct enumeration first. At bounded h, Lagrange inversion leaves only poles at v=±1, so derive parity-specific polynomial formulas in a,b, retaining the small boundary strips. Use exact Hermite minors or Sturm counts to locate a failing integer pair or certify parameter regions. Verify any failure on the original unweighted P_i by independent slot substitution and whole-line Sturm count."
  }
}
