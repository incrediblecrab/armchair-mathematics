```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, prod
import sympy as sp
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Measure the remaining coverage gap with independently checkable index
# patterns. Require a *proved infinite-order point* for every four-subset.
# Seek patterns with disjoint unresolved short five-shapes, counting ALL
# dilates, not just five-subsets whose physical span is at most 18.
N=57
old=(0,10,11,12,23,26,30,37,41,45,48,50,51)
def canon(I):
    a=I[0]; g=gcd(*(i-a for i in I[1:]))
    J=tuple((i-a)//g for i in I)
    return min(J,tuple(J[-1]-x for x in J[::-1]))
@lru_cache(None)
def fac(n):
    return tuple((int(p),int(e)) for p,e in sp.factorint(n).items())
def model(I):
    _,u,v,w=I
    h=w*(v-u); k=u*(w-v)
    g=prod(p**(e//2) for p,e in fac(gcd(h,k)))
    # Middle-root origin: y²=x(x+h)(x-k).
    return h//g**2,k//g**2,F(u*w,g*g)
def infinite(h,k,x):
    # Full rational 2-torsion => torsion exponent divides 24 (Mazur).
    # Check [8]P finite and psi_3(x([8]P)) != 0, exactly.
    x=F(x)
    for _ in range(3):
        a,b=x.numerator,x.denominator
        den=4*a*b*(a+h*b)*(a-k*b)
        if not den: return False
        x=F((a*a+h*k*b*b)**2,den)
    A=h-k; B=-h*k
    return bool(3*x**4+4*A*x**3+6*B*x*x-B*B)
def fast_screen(I):
    _,u,v,w=I
    r=(-v*w,-u*w,-u*v); A=-sum(r); B=sum(s*t for s,t in combinations(r,2))
    X=(u+v+w)**2-4*A; Y=-8*u*v*w-(u+v+w)*X
    return (not Y or any((3*X*X+8*A*X+16*B)**2==(16*A+8*X+T)*Y*Y
                         for T in (4*X,*(16*t for t in r))))
def sq(n): return n>=0 and isqrt(n)**2==n
@lru_cache(None)
def find_point(h,k):
    ds=[1]
    for p,_ in fac(h*k): ds += [p*d for d in ds]
    for cap,den in ((1200,3),(12000,8),(65000,15)):
        for b in range(1,den+1):
            v=b*b
            for d in ds:
                if gcd(b,d)!=1: continue
                for m in range(1,isqrt(cap//d)+1):
                    if gcd(b,m)!=1: continue
                    a=d*m*m
                    for n in (a,-a):
                        if not (-h*v<n<0 or n>k*v): continue
                        y=n*(n+h*v)*(n-k*v)
                        if sq(y) and infinite(h,k,F(n,v)):
                            return F(n,v),F(isqrt(y),b**3)
    return None

four=sorted({canon((0,*c)) for c in combinations(range(1,N),3)})
eligible=[I for I in four if fast_screen(I)]
pts={}
for I in eligible:
    h,k,x=model(I)
    assert not infinite(h,k,x)
    R=find_point(h,k)
    if R is not None: pts[I]=R
uncertain=set(eligible)-pts.keys()
print("four classes; constant point torsion; extra infinite-order witnesses;",
      "not proved positive by this search:",len(four),len(eligible),len(pts),len(uncertain),flush=True)

five={(0,1,4,7,8),(0,1,2,5,9),(0,1,2,4,10),(0,1,7,8,16),(0,1,8,10,16),
      (0,2,7,8,16),(0,1,9,17,18),(0,2,3,4,18),(0,2,4,9,18),(0,3,4,10,18),(0,6,8,9,18),
      (0,4,7,10,14),(0,1,2,4,8),(0,2,3,4,8),(0,3,4,6,12),(0,5,6,7,12),
      (0,5,7,9,14),(0,1,3,7,15),(0,3,8,13,16),(0,7,9,11,18)}
def audit(P):
    S={canon(J) for J in combinations(P,4)}
    exceptional=[]
    for I in sorted(S):
        h,k,x=model(I)
        if I in uncertain: continue
        if I in pts:
            x,y=pts[I]; exceptional.append((I,str(x),str(y)))
        else:
            z=x*(x+h)*(x-k)
            assert sq(z.numerator) and sq(z.denominator)
        assert infinite(h,k,x)
    return len(S),sorted(S&uncertain),exceptional
def short_targets(P):
    return {I for J in combinations(P,5) if (I:=canon(J))[-1]<=18}
def placements(I):
    w=I[-1]
    for d in range(1,56//w+1):
        for J in {tuple(d*x for x in I),tuple(d*(w-x) for x in I[::-1])}:
            for a in range(N-J[-1]):
                yield tuple(a+x for x in J)
def veto(so,I):
    for J in placements(I): so.add_clause([-x-1 for x in J])

n,unk,exceptional=audit(old)
print("turn-8 survivor: distinct four classes, ones not proved positive, additional points",
      n,unk,exceptional,flush=True)
print("turn-8 short targets counting dilates / counting only physical spans",
      len(short_targets(old)),len({canon(J) for J in combinations(old,5) if J[-1]-J[0]<=18}),flush=True)

card=CardEnc.equals(list(range(1,58)),bound=13,top_id=57,encoding=EncType.seqcounter)
so=Solver(name="g4",bootstrap_with=card.clauses+[[1]])
# Target-selection constraints, NOT impossibility certificates: a failed
# point search excludes a pattern only from this witness-finding exercise.
for I in sorted(uncertain|five): veto(so,I)
# Prefer models with exactly one physically short five-placement. Enforce
# at most four hits in every 19-term window other than the chosen one.
# These auxiliary restrictions will be switched off if needed.
skip=list(range(card.nv+1,card.nv+40)); top=skip[-1]
for s in range(39):
    at4=CardEnc.atmost(list(range(s+1,s+20)),bound=4,top_id=top,encoding=EncType.seqcounter)
    top=at4.nv
    for cl in at4.clauses: so.add_clause(cl+[skip[s]])
def get():
    for s in (38,0,19,None):
        ass=skip if s is None else [z if i==s else -z for i,z in enumerate(skip)]
        so.conf_budget(18000 if s is not None else 45000)
        if so.solve_limited(assumptions=ass):
            P=tuple(sorted(x-1 for x in so.get_model() if 1<=x<=N))
            assert len(P)==13 and P[0]==0
            return P,s
    return None,None

used=set(); family=[]
for _ in range(10):
    P,s=get()
    if P is None: break
    n,unk,ex=audit(P)
    assert not unk and not ({canon(J) for J in combinations(P,5)} & five)
    S=short_targets(P)
    # Pigeonhole mod 3 forces five in one residue, hence a primitive
    # five-shape of span <=18 even if their physical span is much larger.
    assert S and S.isdisjoint(used)
    actual=[J for J in combinations(P,5) if J[-1]-J[0]<=18]
    family.append(P); used.update(S)
    print("COVERAGE WITNESS",len(family),P,"all",n,"four-classes positive rank;",
          "exception window",s,"physical short placements",len(actual),
          "distinct short targets incl dilates",len(S),flush=True)
    if len(family)<=2:
        print("short targets",sorted(S,key=lambda I:(I[-1],I)),
              "physical short placements",actual,flush=True)
        print("nonconstant infinite-order witnesses needed for torsion-screened fours",ex,flush=True)
    for I in sorted(S): veto(so,I)
print("pairwise-disjoint short-target families",len(family),
      "their total short classes",len(used),
      "sizes",[len(short_targets(P)) for P in family])
print("Consequent lower bound on additional distinct short five-shape lists if no new long five-shapes are used:",
      len(family),"; no witness is an arithmetic progression or counterexample.")
so.delete()
```
