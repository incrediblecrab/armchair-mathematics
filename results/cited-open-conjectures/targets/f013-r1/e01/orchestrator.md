{
  "action": "deepen",
  "reason": "The parity-cube near-miss gives an exact search criterion: one can test both the missing trivial representation and global effectivity using two short integer convolutions. This targets the obstruction that invalidated the known example.",
  "hypothesis": {
    "idea": "Keep the parity cube and its involution, but replace the simplex with a weighted simplex having several distinct non-unit weights. Search for a sharper local dip in its h*-vector that removes the trivial summand without making the sign multiplicity negative in either neighboring degree.",
    "why": "Let A be the simplex h*-polynomial. The cube has identity numerator (1+t)(1+4t+t²) and involution numerator (1+6t²+t⁴)/(1+t): its fixed-point count at dilation d is (2 floor(d/2)+1)². Its gauge is integer-valued, so taking the free sum with a trivially acted-on simplex multiplies both numerators by A. Thus polynomiality is exactly A(-1)=0. Writing B=A/(1+t), the trivial and sign multiplicity polynomials are respectively T=(1+3t+8t²+3t³+t⁴)B and U=(3t+2t²+3t³)B. The common origin is a fixed interior lattice point.",
    "compute": "Enumerate primitive positive weight vectors q by increasing sum N, prioritizing repeated-weight families (1^s,a^r,b^u). For the simplex on the basis images in Z^len(q)/Zq, compute A=Σ_{k=0}^{N-1} t^{k−Σ_i floor(kq_i/N)} exactly. Filter on A(-1)=0, then require T_m=0<U_m for some m and every coefficient of T and U nonnegative. Guide larger searches by the necessary local condition: if B_x=−v and m=x+2, write b=A_x, c=A_{x+1}, d=A_{x−1}, e=A_{x+2}. Then T_m=0 requires d+e=4v−2(b+c), while neighboring sign effectivity requires 3d≥4v+b and 3e≥4v+c. Verify any hit by reporting q, m and both full multiplicity polynomials."
  }
}
