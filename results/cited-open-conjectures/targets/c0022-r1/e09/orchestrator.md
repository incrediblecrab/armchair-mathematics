{
  "action": "team",
  "reason": "The last reflected case at diameter 11 is cheap to settle. In parallel, a second quotient can expose candidates missed by the one-step cover searches, while a search on explicit group actions avoids the realization problem entirely.",
  "hypothesis": {
    "idea": "Test three sources separately: the remaining (d,k,i)=(11,33,9) arrays; even-diameter reflected graphs reconstructed by reversing both halving and folding; and untested orbital graphs from M23 and M24 actions.",
    "why": "For a bipartite antipodal double of diameter 2m, folding gives a bipartite graph F of diameter m. Halving F gives a graph Q of diameter floor(m/2). Thus realized diameter-3 and diameter-4 arrays can constrain diameters 12 through 18 even when neither intermediate graph appeared in the earlier catalogue.",
    "compute": "1. Enumerate 1=c1≤c2≤c3≤c4≤c5≤16, reflect the array, and isolate θ1. Retain only 25θ1²−648θ1+4191<0; check intersection-number integrality before multiplicities. 2. For each realized Q of valency K and each compatible m, enumerate even k≤K with integral c2=k(k−1)/K. Recover F using c2 B_j=b_{2j}b_{2j+1} and c2 C_j=c_{2j−1}c_{2j}, where B,C belong to Q and b,c to F. Unfold with middle entry k/2, deduplicate against prior screens, and seek an explicit cover only for feasible strict winners. 3. In untested M23 and M24 coset actions, include index-two subgroups of point stabilizers to capture covers. Use orbital multiplication matrices to check connectivity and layer constancy for symmetric relation unions. In every lane require the same interior index to beat both endpoints by exact signs; an array alone is not a counterexample."
  }
}
