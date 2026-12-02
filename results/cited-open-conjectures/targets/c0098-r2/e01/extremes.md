{
  "reduction": "No counterexample exists: every nonplanar p-point set determines at least p+2 directions, and this stronger bound is sharp. Translate the set A to contain 0, so nonplanarity means rank three. This requires four affinely independent points, whose six edge directions are distinct; even before the polynomial obstruction, failure would require p≥7. Let d be the direction count and G(X)=∏_L(v_L·X), taking one nonzero representative per determined direction. By Lemma 7.2, the first nonzero moment F=M_{A,r} has 1≤r≤p−2. If G(u)≠0, the p values a·u are distinct, so F(u)=∑_{t∈F_p}t^r=0. Thus FG is a nonzero polynomial vanishing on PG(2,p). By (7.17), FG=det(X^[p],X,U), where X^[p] is the coordinatewise p-th power and U is homogeneous of degree e=r+d−p−1≥0. For each factor v·X of G, substitute X=sa+tb using an F_p-basis a,b of v⊥. The resulting polynomial identity is 0=(s^p t−st^p)det(a,b,U(sa+tb)), so v·X divides v·U. These are exactly the divisibilities required by Lemma 7.3. If d≤p+1 then e≤r, forcing U=qX and hence FG=0, a contradiction. Therefore e−r=d−(p+1)≥1 in every degree; no tiling hypothesis is needed.",
  "extreme_profiles": "The smallest possible gap Δ=d−(p+1) is 1. To see which statistics attain it on three concurrent independent lines, write A={0}∪⋃ᵢ Tᵢeᵢ, with nonempty Tᵢ⊂F_p*, sizes n₁≤n₂≤n₃, and ∑nᵢ=p−1. Put qᵢⱼ=|Tⱼ/Tᵢ|. A mixed direction is determined by its two-coordinate support and its ratio, so d=3+∑ᵢ<ⱼ qᵢⱼ. Since qᵢⱼ≥max(nᵢ,nⱼ), the exact gap is Δ=1+(n₃−n₁)+∑ᵢ<ⱼ(qᵢⱼ−max(nᵢ,nⱼ)). Thus d/p→1 precisely when all three sizes and all three ratio counts are p/3+o(p). Exact equality Δ=1 requires all six statistics to equal h=(p−1)/3. This occurs precisely when the Tᵢ are cosets of one subgroup of order h: if |Tⱼ/Tᵢ|=|Tᵢ|=|Tⱼ|=h, all h translates Tⱼ/t for t∈Tᵢ coincide, so the multiplicative stabilizer of Tⱼ has order h and both sets are its cosets.",
  "families": [
    {
      "idea": "Sharp family: for every prime p=3h+1, take H={u³:u∈F_p*} and A={0}∪He₁∪He₂∪He₃.",
      "why": "The set has 1+3h=p points and contains the affine frame 0,e₁,e₂,e₃. All three occupancies are equal and no mixed ratio set expands.",
      "compute": "H/H=H. The three axis directions and h directions on each of the three distinct two-coordinate supports give d=3+3h=p+2 exactly. Also M_{A,j}=(∑_{t∈H}t^j)(∑ᵢXᵢ^j), so r=h and e=h+1: the first degree not excluded by Lemma 7.3 is attained.",
      "progress_signal": "Δ=1 for arbitrarily large primes. For p=2147483647 the exact count is 2147483649, without enumerating pairs."
    },
    {
      "idea": "Isolate imbalance: let p=2m+1, let H have order m, and let K≤H have order k<m. Use T₁=K, T₂=H∖K, T₃=H.",
      "why": "The sizes k,m−k,m sum to p−1. Every ratio count is as small as its two occupancies allow, so the entire extra gap comes from unequal sizes.",
      "compute": "Because H∖K is a union of K-cosets, q₁₂=m−k; division into the full subgroup H gives q₁₃=q₂₃=m. Hence d=3m−k+3 and Δ=m−k+1.",
      "progress_signal": "For fixed index j=m/k≥2, d/p→3/2−1/(2j). Even the closest index, j=2, gives leading coefficient 5/4 rather than 1."
    },
    {
      "idea": "Isolate ratio expansion: in the sharp family keep T₁=T₂=H but replace T₃ by (H∖{1})∪{g}, with g∉H.",
      "why": "Size, rank and all three occupancies stay unchanged. Moving one point tests whether equal occupancies alone explain the sharp count.",
      "compute": "Now q₁₂=h, while T₃/H=H∪gH gives q₁₃=q₂₃=2h. Therefore d=5h+3 and Δ=2h+1.",
      "progress_signal": "A single off-coset replacement raises the count by exactly 2(p−1)/3 and changes its leading coefficient from 1 to 5/3."
    }
  ]
}
