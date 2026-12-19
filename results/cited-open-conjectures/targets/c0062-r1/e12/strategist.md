[
  {
    "idea": "Test a 24-fold root-of-unity collision. Let η=(3m,2m,m,0), β=(4,2,1,0), λ=η+β and μ=η+(0,1,2,4). Start with m=4,6,8 and k=2,3,5.",
    "why": "At a primitive (km+1)-st root ζ, all 24 partitions ν=η+πβ have the same Macdonald eigenvalue: Σᵢ ζ^(kνᵢ+4−i)=Σᵢ ζ^(kβᵢ). Six hook exponents of λ are also multiples of km+1. This puts many cancellations at one prescribed order. The existing evidence favors positivity; the collision selects candidates, not signs.",
    "compute": "Keep t indeterminate. Apply the four-variable Macdonald difference operator triangularly in monomials, restricted to [μ,λ]. The prefix-sum gaps are (4,5,4), so there are at most 150 states. Convert the resulting monic polynomial to Hall–Littlewood P on the same interval, multiply by F_λ, cancel exactly and scan every coefficient.",
    "progress_signal": "For each slope, obtain the full normalized coefficient rather than a value at ζ. Verify any negative (λ,μ,k,d) independently by four-variable (4.2)."
  },
  {
    "idea": "Force exactly two boxes of slack across the middle of a four-row extraction: λ=(6s,2s,2s), μ=(4s,4s−2,s+1,s+1), with s=2,3,5 and k=2,5,7.",
    "why": "The middle prefix gap stays at two while the outer gaps grow as 2s and s+1. In (4.2), transferring two units through one cross factor has weight t(t−1); using two distinct factors has weight (t−1)². These compete in the same coefficient, not in isolated q-layers.",
    "compute": "Split the variables into two pairs X,Y. In ∏_{x∈X,y∈Y}(1−y/x)/(1−ty/x), retain total Y-degrees 0,1,2 exactly: larger transfers would require X-degree above λ₁+λ₂. In branching J_λ[X+Y], only six intermediate shapes can contribute: (6s−i,2s−j) with i,j≥0 and i+j≤2. Apply the two within-pair Δ factors, sum all three transfer degrees and divide by (1−t)^(10s).",
    "progress_signal": "Record the three signed contributions at any candidate degree. Only a negative coefficient of their normalized sum counts; the six-shape bound makes a full scan possible even at s=5."
  },
  {
    "idea": "Use a hook as target, with both its arm and the number of alternating strip sizes growing: λ=(3s,3s,2s,s), μ=(2s,1^(7s)), for s=4,6,8 and k=2,3,5.",
    "why": "Unlike a hook source or a fixed-width long-tail calculation, this gives s+1 alternating strip sizes and three independently movable row ends. The entire signed sum is small enough to compute without discarding the large factorial that can restore positivity.",
    "compute": "Set a=2s, b=7s. Let H_{λ/ρ} be the coefficient of u^r J_ρ[X] in J_λ[X+u], r=|λ|−|ρ|. Separating the first variable in (4.2), then using the column formula (5.2) and principal specialization (§2.6), gives B=(t;t)_b Σ_{r≥a} (−1)^(r−a) H_{λ/ρ} q^n(ρ′), summed over horizontal strips λ/ρ of size r. Enumerate ρ=(3s,3s−i,2s−j,s−l), 0≤i,j,l≤s, i+j+l≥2s. There are only 165 terms at s=8.",
    "progress_signal": "Substitute q=t^k, retain (t;t)_b, divide the complete sum by (1−t)^(9s) and scan. A certificate is a specific degree and its exact negative integer; a negative after removing [b]_t! is not one."
  }
]
