{
  "action": "deepen",
  "reason": "Two explicit seed pairs appear to establish the conjecture for every even prime power q ≥ 4. Verifying this would rule out an entire characteristic, rather than just the next F₄ case.",
  "hypothesis": {
    "idea": "Call word products X,Y compatible if their traces are z^r,z^b and tr(XY)=z^(r+b), where r,b are their lengths. In characteristic two, both (X²,XY) and (XY,Y²) remain compatible. Starting from consecutive lengths r,b=r+1, iterating s times therefore gives every integer length from 2^s r to 2^s b. Seeds at (2,3) and (3,4) together cover every n ≥ 2.",
    "why": "Write x=tr(X), y=tr(Y), d=det(X). Cayley–Hamilton gives tr(X³Y)=(x²+d)tr(XY)+dx tr(Y)=x³y; symmetrically tr(XY³)=xy³. These are exactly the cross traces of the two child pairs. Their length intervals meet at r+b, so subdivision leaves no gap.",
    "compute": "Verify the seeds symbolically over any even field with a ≠ 0,1. Set w=1+a, u=w/a and A=T(1)T(a)T(w). Then tr(A)=z³ and tr(A T(t))=z⁴+t z²+w+at. Substituting t=u gives tr(A T(u)²)=z⁵; substituting t=1 gives tr(A T(1)⁴)=z⁷ by Cayley–Hamilton. Thus (T(u)²,A) and (A,T(1)⁴) are the required seeds. Check the all-length induction against the logged reconstruction and lower bound, and independently reconstruct n=43 over F₄ at k=81,82 using (1) to verify closure, distinctness and adjacency."
  }
}
