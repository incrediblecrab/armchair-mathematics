[
  {
    "idea": "Test quadratic Veronese matroids with two different kinds of hyperplane. In PG(2,q), retain the conic XZ=Y² and the k tangents at [1:s:s²] for s=0,…,k−1. Map each retained point to [X²:Y²:Z²:XY:XZ:YZ]. Test q=5,7,11 and k=2,3,4,5.",
    "why": "The original conic gives a uniform rank-five restriction. A pair of retained tangents also gives a rank-five flat, but it contains two long rank-three flats. Varying k changes their relative contributions to flags in one rank-six matroid, rather than mixing polynomials from separate matroids.",
    "compute": "Enumerate ternary quadratics up to scalar, at most 177156 for q=11. Their retained zero sets of Veronese rank five are exactly the hyperplanes. Generate lower flats by closing sets of at most four points. For incidence inversion, group smooth hyperplane sections by size and line-pair sections by their two occupancies and whether the intersection is retained. Compute G=A+Bt+Ct² by Propositions 4.6–4.7.",
    "progress_signal": "D/B²<1/4, where D=B²−4AC, beats the entire grid family. Only D<0 is a counterexample; report q, k and the integer triple (A,B,C)."
  },
  {
    "idea": "Test matroid duals of parallel expansions of the non-Pappus matroid. Use the simple rank-three matroid on A,B,C,a,b,c,X,Y,Z with long lines ABC, abc, AbX, aBX, AcY, aCY, BcZ, bCZ. Replace X,Y,Z by parallel classes of sizes 1≤u≤v≤w≤4, then dualize. As a matched control, impose the additional line XYZ before expansion.",
    "why": "The two inputs differ on just one triple, but in the dual its effect depends on when a flag exhausts each of three series classes. This tests whether a single changed incidence can move two roots together as the rank increases, while holding the ground-set size and multiplicities fixed.",
    "compute": "Let m be the nine class sizes and z the occupancy vector of a subset. Its dual rank is |z|−3+r₀(supp(m−z)), where r₀ is the original rank-three oracle. Keep z precisely when every allowed single-coordinate increment raises rank. There are at most 8000 vectors; a flat of type z contains ∏ᵢ binom(zᵢ,yᵢ) subsets of type y. Use these multiplicities for exact incidence inversion on both inputs.",
    "progress_signal": "Compare the smallest normalized Newton ratio cᵢ²/(cᵢ₋₁cᵢ₊₁), where cᵢ=[tⁱ]G/binom(deg G,i), between matched inputs. A ratio below one certifies failure. Even if all ratios pass, Sturm-test each G: Newton inequalities are not sufficient."
  },
  {
    "idea": "Test two overlapping triangulations of the real projective plane in a simplicial boundary matroid. On vertices ∞,0,…,4 let T consist of {∞,i,i+1} and {i,i+2,i+3} for i modulo 5. Take T, its image under the swap (0 1), and the face {0,1,2}; add any zero, one or two of the five remaining triangles. Use the oriented triangle-to-edge boundary matrix over F₂ and F₃.",
    "why": "Each ten-face triangulation is a circuit over F₂ but independent over F₃. They share six faces, and the added face completes the tetrahedron on ∞,0,1,2 in both fields. Thus the same face list tests two overlapping characteristic-dependent dependencies against a fixed small circuit.",
    "compute": "Each instance has at most 17 columns. Tabulate subset ranks by exact elimination in the chosen field, extract flats by single-element rank increments, and compute G over the integers by incidence inversion. The ambient boundary rank is ten, so G has degree at most four.",
    "progress_signal": "For Q=G/gcd(G,G′), compare its Sturm count on (−∞,0) with deg Q, not deg G. A deficit in either field certifies failure; a deficit in only one isolates a characteristic-dependent example. Record the added faces, field, integer G and both endpoint variations."
  }
]
