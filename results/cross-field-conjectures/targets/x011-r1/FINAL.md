NO COUNTEREXAMPLE CONFIRMED: 11 epochs, 36 sandbox runs.

LOG:
Verdict: The stop conclusion holds. Every parallel qubit strategy satisfies (S₁+S₂)/2 ≤ S_C(n,2) for n≥4, so simultaneous strict advantage is impossible. The bound is sharp. This settles the specified qubit target, not the paper’s question for d≥3.

Reduction. Write s_j=(−1)^(x_j−1), β_n=E|Σs_j| and S_C=1/2+β_n/(2n). Let T_i be marginal Bloch matrices, o_ij the readout Bloch vectors (norm ≤1), and v_j=(T₁ᵀo₁j+T₂ᵀo₂j)/2. Biases and translations vanish in Eq. (61), leaving (S₁+S₂)/2≤1/2+F/(2n), F=E‖Σs_jv_j‖. For perpendicular unit a,b, pair their transposed input Paulis with output Paulis along T₁a,T₂b on different receivers. These anticommuting involutions on the normalized Choi state have expectations ‖T₁a‖,‖T₂b‖, whose squares sum to at most one. Swapping a,b and choosing eigenvectors shows the top two eigenvalues of Q=(T₁ᵀT₁+T₂ᵀT₂)/2 sum to at most one. Since |z·v_j|≤√(zᵀQz), all v_j lie in one ellipsoid with squared semiaxes (q,1−q,1−q), q=max(1/2,λ_max(Q)).

It suffices to bound F for even n. For n+1 vectors, the sum of the n+1 one-coordinate-deleted signed sums is n times the full signed sum. Each deletion retains the same ellipsoid, so the triangle inequality gives F≤(n+1)β_n/n=β_(n+1) for even n. Equality is attainable for every n: encode the majority symbol as a computational-basis state, ties to symbol 1. Use unnormalized Choi J=|000⟩⟨000|+|111⟩⟨111| and computational-basis projectors for every query. J and the effects are positive sums of projectors, Tr_outputs J=I, and each POVM sums to I. Both receivers answer (n+|Σs_j|)/2 queries correctly per string, hence both score exactly S_C.

Even-n certificate. Put β=β_n, u=(1−q)/q. Then F√(1+u)=E√(A²+u‖Y‖²), A=Σs_ja_j, Y=Σs_jt_j, a_j²+‖t_j‖²≤1. By sign symmetry sort 1≥a₁≥⋯≥a_n≥0. Write ℓ=Σa_j, W=Σa_j², h=n−ℓ. For p_n=2^(−n)C(n,n/2), β=np_n; b_n=np_n² increases from 1/2 by b_(n+2)/b_n=1+1/[n(n+2)]. Jensen gives F²≤[W+u(n−W)]/(1+u). Since W≤ℓ, only ℓ>β² and u<u₀=n/β²−1 remain. At h=0 the sum is scalar.

For n=4,6 and ℓ≤m=n−1 use w=1/|Σ_{j≤m}s_j|. Enumeration gives E(1/w)=β, K=E[wssᵀ]=blockdiag(κI_m−γ11ᵀ,κ−γ). Weighted Cauchy gives F²≤β(P+uH)/(1+u), P=aᵀKa, H=κ(n−W)−γ(1−a_n²). The triples (κ,γ,U) are (1,1/6,1/3),(5/6,11/120,5/27). For 0≤u≤U, P+uH is convex: minimum half-Hessian eigenvalues at U are 1/6,143/648 and only increase below U. With e_i=(1^i,0^(n−i)), the clipped simplex vertices are e₀,…,e_m and e_i+(m−i)(e_n−e_i)/(n−i) for i<m. Their maxima at u=0,U are respectively (β,35/18),(β,259/120); affinity gives P+uH≤β(1+u). For u≥U, W≥B=n−β/κ implies H≤β and P≤β; otherwise the Jensen bound at W=B equals β² at U and decreases thereafter.

For n=4,6,8 and 0<h≤1 put G=Σ(1−a_j)², α=β/(n−1), L=α/(2h)+(1−α)/(2(2−h)). Off ties of Σs_j, |A|≥2−h and E[|A|;off ties]=β(1−h/n). On ties, of probability β/n, conditional EA²=(nG−h²)/(n−1) and E‖Y‖²≤n(2h−G)/(n−1). Square-root tangents at h² on ties and A² otherwise give F√(1+u)≤β−α(h²−G)/(2h)+u(2h−G)L. Using h²/n≤G≤h², 2hL≤1 and h(2−h)L≤1/2 bounds this by β+gu, g=1/2+(1−1/n)(1−α/u₀)_+/2. In all three cases g(1+√(1+u₀))≤β, proving F≤β.

Remaining cases. Set D=n−ℓ²/n, k=⌊ℓ⌋, X=2j−2k+ℓ with j binomial(k,1/2). Define f_t(z)=|z|+(t−|z|)_+²/(2t), f₀(z)=|z|. Convexity at fixed ℓ maximizes the axial expectation at (1^k,ℓ−k,0,…). Since E‖Y‖²≤D, tangency gives F√(1+u)≤E f_t(X)+uD/(2t). It suffices that E f_(cD)(X)≤β for c≥c*=(β+√n)/(2β²), since β+u/(2c)≤β√(1+u) through u₀. The representation f_t(z)=max_{|v|≤1}[vz+t(1−v²)/2] gives joint convexity and monotonicity in t. Replacing cD by an affine upper tangent therefore requires only endpoint comparisons on each integer cell.

For n=8 use c=21/40 and tangents at 5 on [9/2,6], at 7 on [6,7]. At ℓ=(9/2,5,6,7), tangent upper bounds (3,13/5,2,1) yield expectations (419/192,227/104,35/16,35/16), all ≤β. For even 10≤n≤98 the reproducible exact certificate is Sage code, not sampling:
for n in range(10,100,2):
    b=n*binomial(n,n//2)/2^n; c=(b+AA(n).sqrt())/(2*b^2)
    for k in range(floor(b^2),n):
        l,r=max(k,b^2),k+1; m=n if r==n else (l+r)/2
        for z in (l,r):
            t=c*(n+(m^2-2*m*z)/n)
            def f(v): return abs(v)+(max(0,t-abs(v))^2/(2*t) if t else 0)
            assert sum(binomial(k,j)*f(2*j-2*k+z) for j in range(k+1)) <= 2^k*b
Of 920 cells, 830 have two strict endpoints, 45 one strict endpoint, and 45 two equalities.

For even n≥100 take c=c*, x=ℓ/n. Since b₁₀₀>5/8, x≥5/8 and t=cD≤(23/16)(1+x)h/√n. For h≥3 round ℓ up to the nearest odd K≥ℓ, increasing the axial expectation at fixed t, and put m=n−K−1. Each signed odd atom has mass ≤p_(K+1); midpoint integration of the convex smoothing excess on [0,2],[2,4],… gives E f_t(X)≤β_K+p_(K+1)t²/6. Summing even return probabilities gives β−β_K≥mp_n/2; monotonicity of b_n gives p_(K+1)/p_n≤1/√x. The sufficient inequality (23/16)²(1+x)²(1−x)h/m≤3√x holds on h-bands [3,6],[6,12],[12,24],[24,∞) using respective lower bounds (47/50,22/25,19/25,5/8) on x and upper bounds (3,2,4/3,8/7) on h/m. For 1≤h<3 round to n−1 with t<1; for 0<h<1, t<h. Neither smooths an atom.

Eq. (68) alone was too weak; earlier crossings were in relaxed upper bounds, and the n=6 grid was not universal. The perpendicular-direction constraint and the deletion identity close the qubit search. No report supplies a strict candidate. For d≥3 the next step is a separate exact classical benchmark: optimize over d decoder strings, assigning each input to one with the most matching coordinates.
