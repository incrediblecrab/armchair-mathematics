{
  "action": "deepen",
  "reason": "Close the gap from hyperbolicity in one direction to stable coordinates. A half-plane homotopy needs only local nonvanishing of p near e/2, not the full hyperbolicity-direction theorem. Success would reduce P to the homogeneous multiaffine stable case, not settle it.",
  "direction": "P",
  "hypothesis": {
    "idea": "For real x and f near e, set q_u(s)=p(x+i e/2+s(e/2+u(f−e))) for 0≤u≤1. Prove q_1(i)=p(x+i f)≠0.",
    "why": "The leading coefficient p(e/2+u(f−e)) stays nonzero on a ball about e/2, so the degree is fixed. For real s, the imaginary part of the input is e/2, hence hyperbolicity at e excludes a zero. All roots of q_0 have imaginary part −1. Continuity of the root multiset therefore keeps every root in the lower half-plane, uniformly in the sense that the same ball works for every x.",
    "compute": "Formalize the fixed-degree root-count invariant first. Then normalize e to the all-ones vector by a linear equivalence. With m(y) the coordinate mean, the invertible map Tε(y)=m(y)1+ε(y−m(y)1) fixes 1. For y>0, each coordinate of y/m(y) is bounded by the dimension, so one ε>0 puts every Tε(y)/m(y) in the proved neighborhood. Homogeneity gives stability of p∘Tε; apply the polarization and cone pullback lemmas. Handle constants and the empty index set separately."
  }
}
