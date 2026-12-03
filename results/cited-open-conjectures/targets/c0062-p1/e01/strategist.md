[
  {
    "idea": "Test whether a negative coefficient appears only at large k, starting with λ=(3,2,1), (4,2,1), and (4,3,1), and every μ<λ in dominance order.",
    "why": "The paper checked these sizes only through k=10. Substituting q=t^k shifts the q^i terms by ki degrees. A positive contribution that masks a negative one at small k may no longer reach the same degree at large k.",
    "compute": "Compute A(q,t)=⟨Jλ(q,t),Q′μ(t)⟩ once per pair by exact Macdonald-to-Hall–Littlewood basis conversion. For nonzero A, put B=deg_t A and test k=11,…,32, 2B+11, and 4B+13 by exact division of A(t^k,t) by (1−t)^|λ|. The last two choices separate the q-layers of the numerator before division.",
    "progress_signal": "Certify any negative degree d independently: writing n=|λ| and aᵢⱼ=[q^i t^j]A, report (λ,μ,k,d) and the negative integer Σ_{ki+j≤d} aᵢⱼ binom(d−ki−j+n−1,n−1). A negative numerator coefficient alone does not count."
  },
  {
    "idea": "Test the balanced three-row target μ=(r,r,r) against λ=(2r,r), for r=5,…,9 and k=2,3,4.",
    "why": "These sizes start at 15, just beyond the published check. The rectangular target admits transfers between all three pairs of variables in the Hall–Littlewood coefficient extraction. Their signed contributions can be computed without constructing a degree-3r transition matrix.",
    "compute": "In three variables compute F=Pλ(z;t^k,t)·∏_{s∈λ}[k arm(s)+leg(s)+1]_t by horizontal-strip Macdonald branching. By (4.2) and Hall duality the desired coefficient is [z₁^r z₂^r z₃^r] F·∏_{i<j}(1−zⱼ/zᵢ)/(1−t zⱼ/zᵢ). Expand each factor with weights w₀=1 and w_h=(t−1)t^(h−1) for h>0. For transfer counts (a,b,c) on pairs (12,13,23), only a+b≤r and b+c≤r can contribute.",
    "progress_signal": "For a suspect degree d, give the exact signed sum of [t^d] wₐwᵦw𝒸 [z₁^(r+a+b) z₂^(r−a+c) z₃^(r−b−c)]F. A negative total certifies the pair; nonnegative totals in every degree rule out that triple (λ,μ,k)."
  },
  {
    "idea": "Test staircase sources λ=(h,h−1,…,1) against near-column targets μ=(2^b,1^(n−2b)), where n=|λ|, h=5,…,8, b=2,3,4, and k=2,3,7.",
    "why": "The single-column coefficient is exactly t^(k n(λ′))[n]_t!, hence cannot fail. Nearby two-column targets instead give the alternating sum (7.2). Binary fillings make that cancellation testable even at n=36.",
    "compute": "Read f_j(t) from (7.2), so Pμ(t)=Σ_{j=0}^b f_j(t)e_j e_{n−j}. Compute H_j=[z^j] H̃λ(1,z;t^(−k),t) by the HHL formula, enumerating only the binom(n,j) fillings with j entries equal to 2. Set βμ=∏_{i≥1}∏_{a=1}^{m_i(μ)}(1−t^a). Hall duality (2.11)–(2.13), the modified-form definition, and simultaneous Macdonald inversion give the desired coefficient exactly as βμ t^(k n(λ′)) Σ_j f_j H_j /(1−t)^n.",
    "progress_signal": "Use b=0 to check the single-column formula, then scan each exactly divided polynomial for b=2,3,4. Retain the f_j and H_j for any negative degree so the certificate can be reproduced from binary fillings rather than a large basis conversion."
  }
]
