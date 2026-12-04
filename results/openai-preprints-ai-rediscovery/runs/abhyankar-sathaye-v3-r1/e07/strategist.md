[
  {
    "idea": "For P in all dimensions, look for polynomial coordinates on the generic fiber over ℂ(t), with t=F, and repair them separately at finitely many values of t.",
    "why": "Suppose g₁,…,gₙ₋₁ in R are generic-fiber coordinates. Clear their inverse denominators to get d(F)Xᵢ=Pᵢ(F,g). If d(c)=0 and the residues of g are algebraically independent modulo F−c, then Pᵢ(c,U)=0 identically. Cancel t−c coefficientwise and repeat: this chart is polynomial over ℂ[t] localized at (t−c). Different charts may handle different roots. If they cover every root, Bass–Connell–Wright gives a symmetric algebra over ℂ[t]; projective modules over this PID are free, so F is a coordinate.",
    "compute": "Formalize the single-root cancellation lemma first. Test chart switching on F=z−xy: use (x,Fy) away from 0 and ((F−1)x,y) at 0. Check the inverse identities by substitution and residue independence by elimination.",
    "progress_signal": "A finite, checkable local-chart certificate for a given F. The unresolved existence questions are explicit: produce the generic chart and find independent reductions at its bad roots."
  },
  {
    "idea": "For not-P, manufacture hypersurfaces with a certified polynomial quotient by exchanging the order of two substitutions.",
    "why": "Over D=ℂ[x,y] or ℂ[x,y,w], start with a known coordinate E=Z−a q(Z), where a∈D is nonconstant. Set G=Z−q(aZ). The quotients by E and G are inverse-isomorphic via substitutions Z↦aZ and Z↦q(Z), since a q(Z)=Z modulo E and q(aZ)=Z modulo G. Thus G has the required quotient before any obstruction test.",
    "compute": "Generate E as the image of Z under short explicit shear words. Factor the gcd of the Z-coefficients of Z−E to obtain choices of a. For each resulting G compute a Gröbner basis of (∂₁G,…,∂ₙG,hG−1). Use E=Z−x(y+Z²) as a control: the exchange gives the graph G=Z−y−x²Z².",
    "progress_signal": "A proper gradient-test ideal gives an algebraic critical point off G=0. Its exact coordinates, the two substitutions, and the original shear word would supply the data for answer_notP. A unit ideal only discards this obstruction."
  },
  {
    "idea": "For n=3, reduce the positive direction to the behavior at infinity of the single fiber F=0.",
    "why": "The quotient makes the zero fiber a smooth affine plane. If 0 is not an asymptotic critical value, the Malgrange criterion makes it a topologically typical value. General fibers are then diffeomorphic to ℂ², hence are algebraic affine planes by Ramanujam’s theorem. Kaliman’s general-fiber theorem then makes F a coordinate.",
    "compute": "Close the graph of (F,(xᵢ∂ⱼF)ᵢⱼ) in ℙ³×𝔸¹×𝔸⁹ by homogenization and saturation. Test whether it meets infinity above (0,0). Calibrate on F=z (empty) and F=x+x²y (nonempty, witnessed by (s,−1/(2s),0) as s→0).",
    "progress_signal": "Emptiness certifies the positive case for that three-variable input using the stated geometric theorems. Nonemptiness is not a counterexample; it identifies exactly the asymptotic obstruction this route must overcome."
  }
]
