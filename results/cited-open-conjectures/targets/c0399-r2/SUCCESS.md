Verifier confirmed a counterexample.

CONSTRUCTION:
Use six mutable vertices and no frozen vertices. Black vertices: b,p,q. White vertices: w,u,v. Γ arrows: w→b, u→p, v→q. Δ arrows: p→v, q→u. No other arrows. Initialize (b,w;p,q,u,v) = (1,3;1,2,3,5). In each sweep mutate all black vertices and then all white vertices, using the updated black values for the white comparisons. This is the disjoint union of an A₂ ⊗ A₁ edge and an A₂ ⊗ A₂ square; Γ = 3A₂, hΓ = 3, n = 6.

VERIFIER:
VERDICT:
{"refutes":true,"reason":"The least labeled period has 96 red mutations, not hΓ·n = 3·6 = 18. Section 2.2 requires a common period, not connectedness or a common blue Coxeter number. Theorem 1.1 gives periods of 5 and 6 sweeps for the two independent components, so 30 sweeps is a period for every labeling. This refutes the statement as written, not a version restricted to connected quivers.","certificate":"Use Γ arrows w→b, u→p, v→q and Δ arrows p→v, q→u, with no frozen vertices. Thus Γ = 3A₂. Starting at (b,w;p,q,u,v) = (1,3;1,2,3,5), equation (2.2), applied black first and then white, gives successive Γ-minus-Δ gaps on (b,w) of (3,2), (−1,−2), (1,3), (2,−1), (−2,1): 6 red in 5 sweeps. On (p,q,u,v) the gaps alternate (−2,2,1,−1) and (2,−2,−1,1): 12 red in 6 sweeps. No gap is zero. The edge state after sweep 1 is (2,−1); the square states after sweeps 2 and 3 are (−3,−2,−3,−1) and (2,1,5,3). These exclude every proper divisor of the respective periods. The first joint return is therefore lcm(5,6) = 30 sweeps, with (30/5)·6 + (30/6)·12 = 96 red and 84 blue."}

