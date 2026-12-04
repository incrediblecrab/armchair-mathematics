{
  "action": "deepen",
  "reason": "At (d,m,r)=(4,4,20), the quadric branch can be narrowed to a plane or quadric surface in the residual’s cubic base. This gives a specific obstruction to test without assuming the residual is reduced.",
  "hypothesis": {
    "idea": "Every length-27 scheme Y in a finite (2,4,4,4) complete intersection satisfies H_Y(5)≥26. This would exclude all 101-point counterexamples lying on a quadric.",
    "why": "Suppose H_Y(5)≤25. After Artinian reduction, Gotzmann persistence forbids h(i+1)=h(i) when 0<h(i)≤i and i≥4, since the quartics have empty projective base. The tail beyond degree 5 has length at least two, forcing h(6)≥2, h(5)≥3, h(4)≥4 and H_Y(3)≤18. Thus any integral surface in the cubic base is a plane or a quadric: a nondegenerate surface has H(3)≥22, and a surface of degree at least three spanning a hyperplane has H(3)≥19.",
    "compute": "First eliminate the case admitting a (2,3,3,4) link. Its residual Z has length 45 and H_Z(2)≤12, hence at least three quadrics. If they have a common linear factor, hyperplane trace and residual give length at most 36+4. Otherwise extend a regular quadratic pair containing the linking quadric to a (2,2,3,4) link. Its residual has length three, but the third independent quadric forces a nonzero Hilbert-function layer in degree at least five by linkage duality. In the remaining surface case, take a hyperplane L containing the plane or quadric surface. Restriction of the at least 17 cubics in I_Y gives H_Res_L(Y)(2)≤8 or ≤2, respectively. Test the hyperplane trace and residual against the required two-dimensional tail, including nonreduced traces."
  }
}
