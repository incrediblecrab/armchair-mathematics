{
  "action": "deepen",
  "reason": "The negative column-8 control is not a counterexample, but it identifies a specific interface to vary. The earlier chain-stretch argument can test that interface at every separation, rather than extrapolating from a few small shapes.",
  "hypothesis": {
    "idea": "Start with the lower tail (5,4,3,2,1) in rows 4–8 and add a column-9 cell to each of its first s rows, for s=0,…,5; call the result T_s. Test λ=(b+9+m,b+7+m,b+5+m,T_s), μ=(7+u+m,6+m,5), with b∈{4,6,8}, u∈{1,2,3}, and m≥0. Prioritize s=0,1,2: these give a legal column-8-only overlap, the smallest legal restoration of column 9, and the original tail.",
    "why": "The parameter s changes the depth of column 9 without deleting a required comparison. Increasing m moves the upper two rows away from the seam while preserving their lengths. From m=2 onward, each increment inserts one unconstrained intermediate position in a row-3 chain, making the slope exactly tractable for unbounded m.",
    "compute": "Check m=0,1 directly. For m≥2 let h=b+m be the row-3 length and r=|λ/μ|−h, independent of m. At t=k, condition on the entries a≤z in row-3 columns 9 and 10 of the m=2 shape. Inserting m−2 cells multiplies that conditioned count by binom(m−2+z−a,z−a), so Ω_m(k) has degree at most k−1 in m. By reciprocity, Ω_m(t)/binom(t+h−1,h) is a degree-r polynomial in t. Interpolate it at k=1,…,r+1 to obtain P(m)=h(h+1)…(h+r)[t]Ω_m(t), of degree at most r in m. Determine whether P is negative at any integer m≥2 by exact root isolation and integer sign checks. For any hit, report λ, μ and independently recompute the full C_j vector and its signed slope."
  }
}
