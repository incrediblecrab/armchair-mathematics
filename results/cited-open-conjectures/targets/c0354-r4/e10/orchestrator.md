{
  "action": "deepen",
  "reason": "Target slack seven. The saturated boundary can be bounded by two neighboring products, leaving only 73 parameter checks for unsaturated families. This tests all shifted families at this slack, not just selected block constructions.",
  "hypothesis": {
    "idea": "At n=p+q+7 with p≥q, the maximum cardinality is 2T, where T=max{L(p+6,3),L(p+4,2)(q+3)}. Test the saturated bound in both orientations, since reverse-complementing a trace swaps p and q.",
    "why": "For a saturated row in boundary-layer form, put a=A, k=4−a, d=p+2a, e=q+2k−1. The layer-density bound is max(i/d,k/e) for i prefix holes. If a=0 or a/d≤k/e, this gives the product P=2L(d,a)L(e−1,k−1). Otherwise put δ=(q−1)/k−p/a>0, f=L(d−2,a−1), g=L(e−1,k−1), u=binom(d−2,a−1), v=binom(e−1,k−1). The excess over P is at most δvL(d−1,a−1)≤2δvf, because (ei/(dk)−1)₊≤δi/d. The neighboring product P′=2fL(e+1,k) satisfies P′−P=2fv[δ+p/a−(p−1)gu/(afv)]. Thus it suffices to check pfv≥(p−1)gu for just (a,k)=(1,3),(2,2),(3,1) under δ>0.",
    "compute": "Verify those three inequalities exactly. For unsaturated rows, enumerate the seven-bit prefix cap cliques with a≤2, pair with reverse-complement suffix caps, and maximize each common trace's weight subject to a+b≤2. Search only q=1,p and the clipped floor and ceiling of L(p+6,3)/L(p+4,2)−3 for 1≤p≤20. The slack-six tail argument transfers: row weights still have degree at most two, and doubling the product preserves its normalized growth on the same residue rays. For any strict excess, output the occupied (trace,a,b) table, verify both pair inequalities including self-pairs, and compare its integer score against the maximum over every product split."
  }
}
