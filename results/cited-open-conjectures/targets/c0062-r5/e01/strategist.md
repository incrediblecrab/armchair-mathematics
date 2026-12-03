[
  {
    "idea": "Test large k at small size, where different powers of q separate after q=t^k. Start with λ=(3,2,1), (4,2,1), and (4,3,1), and all μ strictly dominated by λ.",
    "why": "The paper checked k≤10. A negative contribution at one q-degree might be masked at those k by a positive contribution at another. Separation alone is not a certificate: division by (1−t)^|λ| still mixes degrees.",
    "compute": "Compute A(q,t)=⟨J_λ(q,t),Q′_μ(t)⟩=Σ A_ab q^a t^b once per pair using §2.11. For nonzero A set K=max(11,1+deg_t A) and test k=K,2K,4K by exact polynomial division. For a suspect degree d, independently compute its normalized coefficient as Σ_{ka+b≤d} A_ab binom(|λ|−1+d−ka−b,|λ|−1).",
    "progress_signal": "A negative binomial sum gives the certificate (λ,μ,k,d,value). If all tested quotients are nonnegative, that rules out these separated specializations, not all large k."
  },
  {
    "idea": "Test nearly rectangular three-row targets: λ=(2r+1,r−1), μ=(r,r,r) or (r+1,r,r−1), for r=5,6,7,8 and k=2,3.",
    "why": "These sizes 15–24 exceed the paper’s check. Several monomial weights contribute with opposite signs to the same Hall–Littlewood coefficient. Three variables suffice exactly because Hall–Littlewood P-functions of length greater than three vanish there.",
    "compute": "Use three-variable Macdonald interlacing branching to compute F=P_λ(z;t^k,t)·∏_{x∈λ}[(k·arm(x)+leg(x)+1)]_t. By §4.2 and Hall duality the desired coefficient is [z^μ]F·D(z₂/z₁)D(z₃/z₂)D(z₃/z₁), where D(v)=(1−v)/(1−tv) is expanded at v=0. For a monomial z^α of F, put A=α₁−μ₁ and B=μ₃−α₃. Skip negative A or B; otherwise its multiplier is Σ_{j=0}^{min(A,B)} D_{A−j}D_{B−j}D_j, with D_i=[v^i]D(v).",
    "progress_signal": "A negative [t^d] in the collected sum is decisive. Retain the individual monomial contributions at d so the sign can be audited without reconstructing a full transition matrix."
  },
  {
    "idea": "Probe targets a few boxes away from a single column: λ=(4^h,3²,2,1^h), h=2,3,4, and μ=(2^a,1^{n−2a}), where n=5h+8, a=2,3,4, and k=2,3.",
    "why": "The single-column coefficient is exactly positive, but moving a boxes into a second column replaces that product by the alternating sum in (7.2). This tests whether cancellation first fails near that positive boundary, even for tall shapes of size 28.",
    "compute": "Write P_μ(t)=Σ_{j=0}^a f_j(t)e_j e_{n−j} by (7.2). Set q=t^k, A=1/(1−q) plethystically, and G_j=[u^j]J_{λ′}(t,q)[A(1+u)]. By §§2.11–2.13 and Macdonald duality, the target coefficient is (t;t)_a(t;t)_{n−2a}·Σ_j f_jG_j/(1−t)^n. Compute G_j by alphabet addition: only skew shapes λ′/ν of size j≤4 are needed. Evaluate the straight factor by §2.6 and the skew factor by one-variable branching using A=1+qA.",
    "progress_signal": "First recover the a=0 control q^{n(λ′)}∏_{i=1}^n[i]_t, with n(λ′) as in (2.7). Then a negative coefficient in the fully normalized sum for a≥2, not merely in an individual f_jG_j, certifies failure."
  }
]
