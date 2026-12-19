{
  "action": "deepen",
  "reason": "There is an infinite near-tie worth targeting: for (n,p,q)=(3t+4,t,2t), t≥6, the Katona benchmark is B=L(2t+4,2)=2t²+9t+11, while splitting the two radii gives (t+3)(2t+3)=B−2. The gap stays two as t grows, and the proposed search reduces to a single conflict graph independent of t.",
  "hypothesis": {
    "idea": "Distinguish four coordinates near the boundary between the two product blocks. Allow arbitrary profiles on their labeled traces, including profiles outside both competing products. A coordinated trade starting from B−2 needs a net gain of only three sets.",
    "why": "Take bulk blocks X,Y of sizes t−1,2t+1 and a labeled block C of size four. Both products are representable. For t≥6, self-compatibility forces each retained type to omit i points of X and include j points of Y with i+j≤2: Y must be the low-occupancy block to supply 2t common omissions, X must be high to supply t common ones, and each bulk defect costs two units of the four units of slack.",
    "compute": "Use vertices (i,j,T) with T⊆C and i+j≤2. Two types, including a type paired with itself, are compatible exactly when |T∩U|≥1+i+i′ and 1+|C∖(T∪U)|≥j+j′. Discard failed self-pairs. Search compatible collections with vertex weight binom(t−1,i)binom(2t+1,j). Each collection has a quadratic count, so test its excess over B exactly for integer t≥6. For any win, return t, the retained vertices, the two minimum pairwise margins, and the exact count versus B. If needed, repeat at n=3t+5 with a fifth labeled point and benchmark 2B; the same compatibility inequalities apply."
  }
}
