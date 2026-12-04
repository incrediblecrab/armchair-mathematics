[
  {
    "idea": "Toward P, look for an analytic factorization rather than a compact family of orbit witnesses. Scale T to ‖T‖<1 and use its characteristic function Θ(z)=−T+zD_{T*}(I−zT*)⁻¹D_T, where D_T=(I−T*T)¹ᐟ².",
    "why": "In the Hardy-space model K_Θ=H²(H)⊖ΘH²(H), a factorization Θ=FG into two nonconstant inner functions with unitary boundary values gives the proper nonzero invariant subspace F K_G. This target does not require T or T* to have an eigenvector.",
    "compute": "On z=e^{it} put K=−iΘ*∂ₜΘ. Seek an operator-valued split 0≤L≤K: integrate G′=iGL with G(0)=I, require G(2π)=I, then require both G and ΘG* to have zero negative Fourier coefficients. Calibrate these tests exactly on T=[[0,3/5],[0,0]].",
    "progress_signal": "For this T, the split L=K/2 has monodromy eigenvalues exp(±4πi/5), so it fails despite having the correct determinant winding. In contrast L=diag(1,0) gives G(z)=diag(z,1) and ΘG* is analytic and nonconstant. This gives an exact rejection test for proposed splitting rules; the missing universal step is producing a nontrivial split that passes both tests."
  },
  {
    "idea": "Toward not-P, transfer a Banach-space counterexample through a Hilbert factorization. Start with Read’s invariant-subspace-free operator R on a sum of James-type spaces and test whether some translate R−λI=BA factors through a Hilbert space.",
    "why": "Such a factorization constructs the desired operator. Take H=closure(A X)/(closure(A X)∩ker B) and T=ĀB̄ on H. Here Ā has dense range and B̄ is injective. For any nonzero closed T-invariant M, closure(B̄M) is nonzero and R-invariant, hence equals X. Then TM=ĀB̄M is dense in H, forcing M=H. Injectivity of R−λI ensures H is infinite-dimensional.",
    "compute": "First compute the action of R** on X**/X from its block formulas: it must equal λI because Hilbert-factorable operators are weakly compact. Only if that test passes, seek Hermitian forms gₙ on increasing basis prefixes satisfying ‖(R−λI)x‖²≤gₙ(x,x)≤C²‖x‖² for every prefix vector x, with one C independent of n.",
    "progress_signal": "Two quotient vectors exhibiting nonscalar action rigorously eliminate every translate of that R. In the other direction, a proved uniform prefix bound suffices: a diagonal limit gives a global form, and completion in its seminorm gives the factorization. The transfer lemma itself is a separate Lean target."
  },
  {
    "idea": "Calibrate finite tests for not-P against a false positive with a sharp threshold. Take T to be multiplication by t on L²[0,1], and test all vector pairs in E_d, the polynomials of degree less than d.",
    "why": "T has the invariant subspace L²[0,1/2], yet every nonzero polynomial vector is cyclic. This distinguishes success on an entire dense polynomial core from the all-vector assertion a counterexample needs.",
    "compute": "Prove that powers k=0,…,2d−2 detect every nonzero pair p,q in E_d: if all moments ∫tᵏp·conj(q) vanished, testing against the polynomial conj(p)q would give ∫|pq|²=0. Prove sharpness for d≥2 by factoring the shifted Legendre polynomial of degree 2d−2 into two real factors of degree d−1; all moments through 2d−3 then vanish.",
    "progress_signal": "There is also an exact conditioning benchmark: for normalized p=t^(d−1) and q=(1−t)^(d−1), the largest absolute moment over every k≥0 is 1/binom(2d−2,d−1), attained at k=0. Thus even a sharp finite-degree detection theorem can coexist with exponentially weak separation and an actual invariant subspace."
  }
]
