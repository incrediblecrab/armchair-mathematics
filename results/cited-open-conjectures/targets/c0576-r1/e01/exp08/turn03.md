```python
from itertools import combinations, combinations_with_replacement
from math import lcm
import sympy as sp

def rays(q):
    g=q*q+q+1
    R=sp.Matrix([(0,0,0,1,0,0),(0,0,0,0,1,0),(0,0,0,0,0,1),
        (0,1,0,-q,-1,0),(0,1,0,0,-q-1,0),(0,0,1,0,-g,0),
        (0,0,1,0,-q*q,-1),(1,-g,0,g-1,0,0),(1,-q*q,-1,0,q*q,0),
        (1,0,-q-1,0,0,q)])
    out={}
    for I in combinations(range(R.rows),5):
        N=R[list(I),:].nullspace()
        if len(N)!=1 or not N[0][0]: continue
        v=N[0]/N[0][0]
        if min(R*v)<0: continue
        v=v*int(lcm(*(int(t.q) for t in v)))
        out.setdefault(tuple(map(int,v)),I)
    return sorted(out),out

# Write F=-6chi as a homogeneous cubic in the six coordinates and e,
# with e=1 giving the finite Euler characteristic, e=0 the volume.
def cubic(q,v,e):
    a,h,j,x,y,z=v
    g=q*q+q+1
    F=(a-e)*(a-2*e)*(a-3*e)
    for n,t in ((q**4*g,h),(q+1,j)):
        F-=n*t*(t-e)*(t-2*e)
    for n,b,t,s in ((q**6,g-1,x,a-g*h),
                    (q*q*(q+1)*g,q*q,y,a-q*q*h-j),(1,q,z,a-(q+1)*j)):
        F-=n*(3*(s+b*t-e)*t*(t-e)-b*t*(t-e)*(t-2*e))
    return F
def add(u,v):
    return tuple(x+y for x,y in zip(u,v))

# Use transverse size A=a-z (zero just on the pencil ray B).
# For fixed A0, homogenize at e=(a-z)/A0. The sign of the cubic
# follows if all polarized coefficients on ray triples are nonnegative.
def test(q):
    rs,active=rays(q)
    if q==2: print("Active-row templates:",[active[v] for v in rs])
    triples=list(combinations_with_replacement(range(len(rs)),3))
    pairs={(i,j):add(rs[i],rs[j]) for i,j in combinations_with_replacement(range(len(rs)),2)}
    sums=[add(pairs[i,j],rs[k]) for i,j,k in triples]
    keys=set(rs)|set(pairs.values())|set(sums)
    # Extract the four coefficients of n^3 F(v,(a-z)/n) exactly.
    coef={}
    for v in keys:
        d=v[0]-v[5]
        V=cubic(q,v,0)
        K=-6*d**3
        f1=cubic(q,v,d); fm=cubic(q,v,-d)
        coef[v]=(V,(f1-fm)//2-K,(f1+fm)//2-V,K)
    cc=[]
    for (i,j,k),total in zip(triples,sums):
        vs=(rs[i],rs[j],rs[k])
        ps=(pairs[i,j],pairs[i,k],pairs[j,k])
        cc.append(tuple(coef[total][l]+sum(coef[v][l] for v in vs)-
                        sum(coef[p][l] for p in ps) for l in range(4)))
    def shifted(C,t):
        u,v,w,b=C
        return (u,3*u*t+v,(3*u*t+2*v)*t+w,((u*t+v)*t+w)*t+b)
    badlead=[(T,C) for T,C in zip(triples,cc) if next((a for a in C if a),0)<0]
    if badlead:
        print("q, permanently failing triples, examples:",q,len(badlead),badlead[:4])
        return
    lo=-1; hi=1
    while any(min(shifted(C,hi))<0 for C in cc): hi*=2
    while hi-lo>1:
        m=(hi+lo)//2
        if all(min(shifted(C,m))>=0 for C in cc): hi=m
        else: lo=m
    print("q, ray count, polarized triples, sufficient transverse threshold:",
          q,len(rs),len(cc),hi)
    print("Obstructions just below threshold:",
          [(T,C) for T,C in zip(triples,cc) if min(shifted(C,hi-1))<0][:3])
for q in (2,3,4,5,7,8,11,16,31):
    test(q)
```
