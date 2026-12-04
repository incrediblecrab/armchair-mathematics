[
  {
    "idea": "At n=4 or 6, test whether an interior channel anisotropy escapes the reported small-case bounds.",
    "why": "The evidence favors no sharing, but the box counts do not certify these two cases. The potentially worst anisotropy inside each region can be located analytically, without reconstructing the boxes.",
    "compute": "Use the log’s ℓ=k+r, D, atoms z_j and weights w_j. For each prefix of atoms sorted by z_j, let p=Σ_active w_j, B=Σ_active w_j z_j² and C=Σ_inactive w_j z_j. At the optimizing τ, uD=pτ²−B, and the score bound in F units is R=√D(C+pτ)/√(D+pτ²−B). Its derivative in τ has the sign of D−B−Cτ. Thus test only feasible interval endpoints and τ=(D−B)/C when C>0. Impose 0<u≤1, the active-atom inequalities and the strict Jensen filter from the log. This leaves univariate sign tests in r, solvable by Sturm isolation. The cases u=0 or D=0 are scalar.",
    "progress_signal": "An exact (ℓ,u) where both Jensen and R exceed β identifies a gap in the small-case argument, not a protocol. Infeasibility independently certifies both bases and their odd successors."
  },
  {
    "idea": "For even 10≤n≤98, test whether the prescribed τ oversmooths a binomial atom on a narrow interval missed by the fixed-τ certificate.",
    "why": "This tests the choice of τ rather than the optimization over channel anisotropy. It can be checked without trusting any of the reported 851 crossings or their active-atom labels.",
    "compute": "On each relevant ℓ=k+r interval, τ(r) is a concave quadratic. Replace it by an affine tangent T(r), which bounds it above. The identity f_t(z)=max_{|v|≤1}[vz+t(1−v²)/2] makes f jointly convex and nondecreasing in t. Thus Σ_j w_j f_{T(r)}(2j−k+r) is convex in r: two endpoint comparisons in Q(√n) certify the entire interval. Bisect inconclusive intervals; on any unresolved piece use exact univariate root isolation on the original hinges. Use f_0(z)=|z| at ℓ=n.",
    "progress_signal": "Only a point where the original expectation exceeds β counts as a fixed-τ failure; a tangent exceeding β does not. Reoptimize τ at any such point before attempting a physical realization."
  },
  {
    "idea": "At n=6, test six inequivalent, noncoplanar readouts on a symmetric isometry that saturates the top-two-axis constraint.",
    "why": "This tests a physical protocol directly. The third Bloch axis survives, the settings need not be bit-transitive, and the two receivers have identical scores, so a strict crossing cannot be an artifact of averaging.",
    "compute": "Set A=√q, B=√(1−q). Take V|0⟩=((A+B)|00⟩+(A−B)|11⟩)/√2 and V|1⟩=(|01⟩+|10⟩)/√2. Both marginal Bloch matrices are T=diag(A,B,AB). Choose six distinct w from {−2,0,1}×{−1,0,2}; use unit readout vectors o(w)=(1−δ²|w|²,2δw_x,2δw_y)/(1+δ²|w|²), with δ=2^(−j), 2≤j≤7. Test q=m/32 for 17≤m≤31 and q=1−2^(−m) for 6≤m≤16. For each choice compute F=E_s‖Σ_j s_j T o_j‖ using 32 antipodal representatives and certified rational square-root bounds.",
    "progress_signal": "F>15/8 gives both scores exactly as 1/2+F/12>21/32. The certificate is J=|v⟩⟨v| with v=Σ_b |b⟩⊗V|b⟩ and V†V=I; the POVMs are the projectors (I±o_j·σ)/2. Alice uses the normalized signed sum as her Bloch vector, or the maximally mixed state when it vanishes. No crossing excludes only this finite family."
  }
]
