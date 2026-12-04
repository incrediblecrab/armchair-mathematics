{
  "action": "deepen",
  "reason": "A 13-hit window at N = 57 must contain five hits spanning at most 18 index steps: split its 12 gaps into three groups of four, whose spans sum to at most 56. Within those five hits, the first or last three span at most 9 steps. Reversing if necessary gives just 36 seed patterns to search, without bounding the modulus.",
  "hypothesis": {
    "idea": "A large-modulus winner at N = 57 may come from a short three-square seed with a small rational parameter, two further hits by index 18, and 13 hits in the full window.",
    "why": "Normalize the first seed square to 1. For seed indices 0,i,j with 0<i<j≤9, the other roots v,w satisfy j(v²−1)=i(w²−1). The line w=1+t(v−1) parametrizes every nonconstant rational seed. A small numerator and denominator for t can still produce a large integer common difference.",
    "compute": "Enumerate reduced t=h/k with k>0 and max(|h|,k)≤2048 for all 36 pairs. Skip j=i t²; otherwise set v=1+2(it−j)/(j−i t²) and D=(v²−1)/i, discarding D=0 but keeping both signs. Use exact rational-square tests on 1+nD: require two more hits for j<n≤18, then slide a 57-term window over offsets −56 through 56, retaining windows containing the seed. For any 13-hit window starting at s, set L=denominator(D), a=L²(1+sD), q=L²D, and report 13 indices and integer roots; the benchmark has exactly 12 hits. A negative result excludes only the searched parameter heights."
  }
}
