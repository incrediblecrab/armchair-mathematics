[
  {
    "idea": "Unfold the F4 example in Table 1 into E6 so that its known detector becomes a two-step move rather than a reflection.",
    "why": "Under the E6 diagram involution, the F4 generators 1,2,3,4 unfold to 15,24,3,6 in the paper’s numbering. For the folded top 312312, the degree rises from 6 at e to 7 at generator 2. Its unfolded move is s₂s₄, a product of commuting reflections. It cannot itself be a reflection, but its endpoint might still have positive defect while both intermediate vertices have zero defect.",
    "compute": "Take J={1,3,5,6}, x=w₀(J), and w=max(unfold(312312)W_J). Test this square first, then all comparable involution-fixed endpoints among the 96 fixed maximal representatives. Use subword Bruhat order on the full 2,160-coset quotient and all 36 E6 reflections for degrees. Do not restrict witnesses or detectors to involution-fixed vertices.",
    "progress_signal": "For the seed, look for d_w(x)=d_w(s₂x)=d_w(s₄x)=ℓ(w)<d_w(s₂s₄x). That isolates the proposed mechanism; it is a counterexample only if every other upward reflection neighbor of x in M_J also has degree ℓ(w)."
  },
  {
    "idea": "Look for a five-of-six A2 slice at a nonspecial vertex of affine C3, with both positive neighbors failing maximality.",
    "why": "Short-root mirrors using three coordinate indices generate finite A2 subgroups unavailable in the affine C2 scan. If x is the slice minimum and only the A2 maximum is missing, the two upward slice neighbors both gain one in slice degree. Proposition 3.3 makes both ambient defects positive when q_w(x)=0. The question is whether either neighbor is the maximal representative of its coset.",
    "compute": "Use the alcove 1/2≥v₁≥v₂≥v₃≥0, with walls numbered 0 through 3 in that order. The vertex p=(1/2,0,0) has J={0,2,3}. Enumerate tops w=u w₀(J) with u minimal and ℓ(u)≤14. Obtain interval orbit points from subwords of u. By Lemma 6.1, the full degree is 5 plus the number of distinct other interval points reached across mirrors vᵢ=k/2 or vᵢ±vⱼ=k, k integral. For each such mirror t, test descents on tx itself, not on its maximal lift.",
    "progress_signal": "Count zero-defect starts with a five-of-six slice where neither positive slice neighbor retains J. For each, check every remaining mirror: a certificate gives x,w, either rejected neighbor as the positive witness z, and the degree of every actual upward maximal neighbor."
  },
  {
    "idea": "Glue two degree-monotone B3 quotients along B2 and search tops whose reduced words alternate between the two factors.",
    "why": "Set m_ab=m_cd=3, m_bc=4, m_ad=∞, and m_ac=m_bd=2. Then W is the crystallographic amalgam W_abc *_{W_bc} W_bcd. For J={b,c}, neither B3 factor alone can have positive defect above a zero start, by Theorem 1.7 and Lemma 6.1. Alternating factors tests whether reflections involving both sides can create such a witness without creating a maximal detector.",
    "compute": "Take w=max(r₁⋯rₖW_J) for 2≤k≤4, alternating nonidentity minimal right-coset representatives from the two factors, with Σℓ(rᵢ)≤9. Each factor offers just five nonidentity choices, and ℓ(w)≤13. Build each full interval by subwords. At every vertex delete each letter of one reduced word, retaining nonreduced products; reverse these downward edges to recover all upward neighbors and exact degrees.",
    "progress_signal": "For each block count, record the minimum number of positive maximal neighbors over zero-defect maximal starts with positivity above; report an empty class separately from a minimum of zero. Only the latter supplies a candidate: emit reduced words for x,z,w and the complete maximal-neighbor degree list."
  }
]
