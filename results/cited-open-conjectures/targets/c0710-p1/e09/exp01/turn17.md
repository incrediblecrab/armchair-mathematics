```python
from itertools import product
from math import gcd, isqrt
from sympy import symbols, sqrt, expand, cancel, factor, simplify

# Close the elementary reductions independently of the earlier step sweep.
# Shift to the first square w^2. Thirteen hits imply 24w+144 <= span*q,
# including when w=0. Search all such starts, not just primitive ones.
for span in (53,54):
    starts=0
    best=0
    example=None
    for q in range(1,169):
        for w in range((span*q-144)//24+1):
            starts+=1
            hits=[(i,isqrt(w*w+i*q)) for i in range(span+1)
                  if isqrt(w*w+i*q)**2==w*w+i*q]
            if len(hits)>best:
                best=len(hits)
                example=q,w*w,hits
    print("span",span,"starts satisfying necessary inequality",starts,
          "maximum within those starts",best,"witness",example)
    assert best==12

# For q>168 in primitive form, Table 2 bounds every length-51 window
# by 10. Only the end blocks of size N-51 can be outside some such
# window. Compute their forced hits without assuming Q(54) beforehand.
for N in (54,55):
    h=N-51
    edge=tuple(range(h))+tuple(range(51,N))
    pats=[]
    for flags in product((False,True),repeat=len(edge)):
        J={d for d,hit in zip(edge,flags) if hit}
        if any(set(range(j,j+4))<=J for j in range(N-3)): continue
        if any(sum(d<s or d>=s+51 for d in J)<3 for s in range(h+1)): continue
        if N==55 and not {0,54}<=J: continue  # follows from N=54
        pats.append(tuple(sorted(J)))
    print("N",N,"possible boundary hits for a 13-hit progression:",pats)
    if N==54: assert pats==[(0,1,2,51,52,53)]
    else: assert len(pats)==8

# Direct polynomial identities for the two decisive elliptic covers.
# Use normalized s=u/v. The denominator of X occurs to the fourth
# power in the pullback. This avoids reliance on coordinate changes
# or scale reductions inside the descent routines.
s=symbols('s')
for label,D,m,L,H,U,V,e1,e2,A,B,s0,Y0,tw in [
    ("real",sqrt(17),-14-6*sqrt(17),5-s,7*s+1,s+sqrt(17),sqrt(17)*s-1,
     (13+3*sqrt(17))/2,(-149+3*sqrt(17))/2,None,None,1,63+27*sqrt(17),2),
    ("imaginary",sqrt(-2),901/2 if False else 901*symbols('unused')**0/2,
     7+sqrt(-2)*s,s-5*sqrt(-2),54*s*s-3,1,
     None,None,-631*sqrt(-2),-199121,-1,689*symbols('unused')**0/2+1219*sqrt(-2)/4,3)
]:
    if e1 is not None:
        A=-(e1+e2)
        B=e1*e2
    # f(X)*H^4 = c * L * H * U * V.
    numer=expand(m*(m*m*L*L+A*m*L*H+B*H*H))
    c=simplify(cancel(numer/(U*V),extension=D))
    assert not c.has(s) and simplify(expand(numer-c*U*V))==0
    F0=expand((L*H*U*V).subs(s,s0))
    assert simplify(c*F0-Y0**2*H.subs(s,s0)**4)==0
    # L*H*U*V has squareclass tw on this cover. Its base value
    # already has that class, certifying the constant multiplier.
    witness=16 if label=="real" else 17*(1-D)
    assert simplify(F0-tw*witness**2)==0
    yscale=simplify(Y0*H.subs(s,s0)**2/(tw*witness))
    assert simplify(c-tw*yscale**2)==0
    print(label,": X multiplier",m,"pullback constant",c,
          "= twist times (",yscale,")^2; base quartic value",F0)

print("benchmark roots and indices:",[(isqrt(1+24*n),n) for n in range(55)
                                       if isqrt(1+24*n)**2==1+24*n])
```
