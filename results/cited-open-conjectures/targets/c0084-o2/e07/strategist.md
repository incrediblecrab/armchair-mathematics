[
  {
    "idea": "Split the two known affine G₂ detectors by changing the relation between 0 and 1. Set J empty and take (m₀₁,m₀₂,m₁₂)=(6,3,6), with seed w₀=12120121201212012121 and x₀=20120121201212.",
    "why": "In affine G₂ exactly two of the six upward neighbors of x₀ detect. Changing m₀₁ from 2 to 6 gives a surjection from the new group onto the old one: every reduced spelling of w₀ still has length 20 upstairs, but interchanging 01 and 10 can now give different tops. This tests whether the two detectors depend on identifications that the positive above x does not need.",
    "compute": "Generate affine reduced spellings of w₀ by braid moves and test up to 32 distinct lifted tops w, starting with the displayed spelling. In each subword ideal retain every length-14 x mapping to x₀. Build all reflection edges by single-letter deletion from one reduced word per upper endpoint, retaining nonreduced deletion products. Check every upward neighbor of x, not just lifts of the two old detectors.",
    "progress_signal": "Track the two old detector fibers separately. The decisive lift has d_w(x)=20, degree 20 at every upward neighbor, and an explicit z≥x of degree greater than 20. Losing both old detectors but gaining a new one is a near miss, not a witness."
  },
  {
    "idea": "Force a positive two reflection steps from the source using a five-vertex A₂ slice in the indefinite triangle (m_ab,m_bc,m_ac)=(3,4,∞), with J empty.",
    "why": "Let p=gag⁻¹ and r=gbg⁻¹. If y is minimal in ⟨p,r⟩y and the slice contains everything except prpy, its degree is 2 at y and 3 at py. This conjugate of a standard A₂ is maximal dihedral, so Proposition 3.3 forces q_w(py)>0 whenever q_w(y)=0. For any lower cover x of y, py has the same length parity as x and therefore cannot itself be a reflection neighbor of x.",
    "compute": "Use g in {c,ac,bc}, coset minima y of length at most 4, and tops w of length at most 13. First intersect the Bruhat filters pr y≤w and rp y≤w and exclude prp y≤w; these tests specify the slice exactly. Only for surviving pairs compute degrees at y, its lower covers x, and the full upward stars of zero covers x.",
    "progress_signal": "Among pairs with q_w(y)=0, minimize the number of positive upward neighbors at a zero lower cover x. A count of zero gives the explicit positive z=py; record reduced x,w,z and the exact degrees at z and throughout the star of x."
  },
  {
    "idea": "Look for a defect at a non-reflection while every reflection below an involutive top is regular. Fix x=e, J empty, and (m_ab,m_bc,m_ac)=(6,6,2).",
    "why": "At e the entire upward star is precisely the set of reflections below w. For w=w⁻¹, inversion preserves the interval and degrees, so a positive non-involution and its inverse can both escape that star. The finite B₃ top s₂w₀ from Table 1 and Lemma 6.1 is a control: it is involutive and has a zero at e below a positive, although s₂ detects it there.",
    "compute": "Test distinct full-support tops w=u h u⁻¹ with h in {b,ac,(ab)³}, ℓ(u)≤6, and ℓ(w)=2ℓ(u)+ℓ(h). For each subword ideal first compute M=Σ_{v≤w}(2ℓ(v)−ℓ(w)). This equals Σ_{v≤w}q_w(v), since each v has exactly ℓ(v) downward reflection edges. Discard M=0 and tops with other than ℓ(w) reflections below them. For the rest, compute exact degrees at all those reflections by reduced-word deletion.",
    "progress_signal": "Report M alongside the number of positive reflections for each retained top. Positive M with zero positive reflections certifies failure at e; extract a specific positive z from the same ideal and record its degree and the complete reflection-degree list."
  }
]
