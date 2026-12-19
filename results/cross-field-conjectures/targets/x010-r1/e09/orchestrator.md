{
  "action": "deepen",
  "reason": "Split two adjacent hubs rather than a leaf. The four-state design below survives both splits with exactly A=B=8/5, so only the dictionary upper bound needs to be found. The unsplit polygon has a whole interval of sharp support directions, not just one direction to test.",
  "hypothesis": {
    "idea": "Take ρ=3, L=(2,−2), H=(1,1), d(t)=(1,−t), and P=conv{L,−L,H±εd(t),−H±εd(s)}. For 1/3<t,s<3 and sufficiently small ε>0, the two hubs H and −H lie inside distinct short sides. Test whether unequal slopes prevent the dictionary from replacing both hubs simultaneously.",
    "why": "In path order L,H,−H,−L, the masses (1,4,4,1)/10 and successive conductances (2,3,2)/10 satisfy (2.1) and give A=B=8/5 for every parameter choice. At ε=0, |3u+v|≤4 and |u+3v|≤4 imply 9A+B≤16 and A+9B≤16 because E[uv]=0. Thus every weight α in [1/10,9/10] exposes the planted pair before the split.",
    "compute": "Start with rational slopes t,s in {1/2,2/3,1,3/2,2,5/2}, t≠s, and ε=1/16,1/64,1/256. Compute the full dictionary at each actual ε, including roots on the short sides, and minimize its support bound over α∈[0,1]. If a bound falls below 8/5, certify it at that fixed rational parameter with exact dictionary vectors, checking every pair-work inequality and every site bound. A missing hub or a negative derivative for only one LP basis is not a separation."
  }
}
