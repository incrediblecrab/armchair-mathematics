SUCCESS: 1 epochs, 2 sandbox runs.

LOG:
Conjecture 1 is false. The reported C₄ triple has an exact all-t certificate: its odd constituent is (t+3)(t+1)(t−1)/48, with linear coefficient −1/48. The following derivation verifies the report without interpolation or an assumed period bound.

Use λ=(5,5,5,5), ν=(11,10,8,6), μ=(15,10,10,10) in standard e-coordinates, and write m(t)=c^{tμ}_{tλ,tν}. In Steinberg’s formula, ρ=(4,3,2,1). Before Weyl sign changes the partition-function argument has coordinate sum 10t. Any sign change lowers it by at least 2(5t+1)>10t. Every positive root has nonnegative coordinate sum, so only ordinary permutations contribute. Since λ is constant across coordinates, its permutation alternant cancels the partition-function factors for eᵢ−eⱼ, leaving F(x)=∏_{i≤j}(1−xᵢxⱼ)⁻¹.

Set κ=t(μ−λ) and A_b=Σ_{p∈S₄} sgn(p)x^{p(b)}. By symmetry of F, the remaining signed sum is m(t)=[x^{tν+ρ}] F A_{κ+ρ}. The alternant formula A_{κ+ρ}=s_κ A_ρ therefore identifies m(t) with the Schur coefficient of s_{tν} in F s_κ. Now s_κ=(x₁x₂x₃x₄)^{5t}s_{(5t)}, so removing the determinant factor changes the target to β=(6t,5t,3t,t). By the Littlewood identity F=Σ_γ s_{2γ} and the Pieri rule, m(t) counts even-row partitions (a,b,c,d) of size 10t satisfying 6t≥a≥5t≥b≥3t≥c≥t≥d≥0.

Subtract the lower endpoints: (u,v,w,z)=(a−5t,b−3t,c−t,d). These are nonnegative, sum to t, and automatically satisfy all upper bounds. The even-row condition says u,v,w≡t (mod 2) and z is even. For even t, dividing by two gives four nonnegative integers summing to t/2. For odd t, subtracting one from each of u,v,w before halving gives sum (t−3)/2. Thus m(1)=0, m(3)=1, and stars and bars gives both constituents below. This count establishes the parity formulas for all t; the report’s finite sampling and degree bound are unnecessary.
