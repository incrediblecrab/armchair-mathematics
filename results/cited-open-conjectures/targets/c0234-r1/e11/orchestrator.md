{
  "action": "team",
  "reason": "No counterexample is known. At (22,5), just 62,500 polynomial cases can decide the first unresolved half-length exactly. In parallel, the rational construction could settle n=13 across many fields, and a five-edge substitution gives a concrete candidate for the next F₄ gap.",
  "hypothesis": {
    "idea": "Test (22,5) exhaustively, lift the n=11 rational construction to n=13, and test a length-25 matching word over F₄.",
    "why": "Only the first test can certify nonexistence. The F₄ candidate has a specific algebraic basis: an internal four-vertex path with weights (1,ω,1) has determinant Q₄=x⁴+ωx²+1 and endpoint minor Q₃=x³+(ω+1)x. Since xQ₄+ωQ₃=x⁵, eliminating these paths should replace x by x⁵ in a passing five-cycle.",
    "compute": "1. At (22,5), enumerate all c≠0 and deg d≤5. For each F=c+s(cs⁶−d)d, enumerate every degree-(6,6) split be=F, retaining multiplicities and scalar factors. Peel the resulting matrices and replay any success via (1). If none succeeds, document exhaustion. 2. Over Q set B=(1−s)⁶, H=t²/(1+t), and lift D(1)=t to deg D≤5 so B divides F=H+s(Hs⁶−D)D. Peel [[B,z(D/H−s⁶)],[-zD,F/(HB)]] with s=z². Try small rational t outside {0,−1,−2}; replay successful words and intersect their bad-prime sets. 3. Over F₄ take A=(ω,ω,ω²,ω²,ω²), aᵢ=ωAᵢ, and concatenate the five cyclic blocks (aᵢ,1,ω,1,ω−aᵢ₊₁). Their products are Aᵢ/Aᵢ₊₁=(1,ω²,1,1,ω), a passing five-cycle profile. Compute P_e directly for the 25 weights; if P_e=x²⁵, convert to increments and replay all 50 moves at k=46."
  }
}
