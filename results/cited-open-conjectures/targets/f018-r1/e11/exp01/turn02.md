```python
from math import comb
from fractions import Fraction
from functools import lru_cache
from collections import Counter
from random import Random

# At i=m the two D-resolutions coincide term by term. At m-1 there is
# one leftover Y; at m+1, one J. Route Y*J=X to the same r-sum, and
# the rest, Y*J-X=D, to the next r-sum. Test against the full square.
@lru_cache(None)
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def core(P,load):
    # For all r: [load] 13hat^A 17hat^B 18hat^F Z^(c+r) (es)^r X^(n-r)
    A,m,n,B,c,F=P
    a,b,g,d,f=load
    ell=g+d-n
    out=[0]*(min(m,n)+1)
    if min(load)<0 or ell<0 or f<n: return out
    for k in range(min(B+F,ell,a)+1):
        z=ell-k
        vcount=b-n-c+z
        uv=sum(C(A,q)*C(B+F-k,vcount-q)*C(A-q+z,a-k)
               for q in range(max(0,vcount-(B+F-k)),min(A,vcount)+1))
        if not uv: continue
        for y in range(max(0,k-B),min(k,F)+1):
            pref=uv*C(F,y)*C(B,k-y)
            for r in range(max(0,z-c,n-d),min(len(out)-1,g)+1):
                wing=sum(C(ell-y,g-r-j)*C(y,j)*C(B+c-ell+y+g-j,f-n)
                         for j in range(max(0,g-r-(ell-y)),min(y,g-r)+1))
                out[r]+=pref*C(c+r,z)*wing
    return out

shifts=((-1,-1,0,0,0,0),(-1,0,0,-1,0,-1),(0,0,-1,-1,-1,-2),
        (0,-1,0,0,-1,-1),(0,0,-1,0,-1,-1),(-1,-1,1,0,0,0))
def tcenter(P,i,load):
    I,U,V,S,T,E=[j+sum(x*h[k] for x,h in zip(P,shifts))
                  for k,j in enumerate((i,*load))]
    return U,I+V,-U-V+T,S,E-S-T,T

def cross(P,load):
    A,m,n,B,c,F=P
    a,b,g,d,f=load
    K=[C(m,r)*C(m+n-r,m) for r in range(min(m,n)+1)]
    mid=[x*y for x,y in zip(K,core(P,load))]
    def scaled(loads,left):
        v=[sum(row) for row in zip(*(core(P,p) for p in loads))]
        return [v[r]*(C(n,r)*C(m+n-r,m-1-r) if left
                      else C(m,r)*C(m+n-r,m+1)) for r in range(len(K))]
    lv=scaled([(a,b-1,g,d,f-1)],True)  # ev from Y
    ls=scaled([(a,b,g-1,d,f-1),(a-1,b,g-1,d,f-1)],True)
    rt=scaled([(a,b+1,g,d,f+1)],False) # t from J; undo the X in core
    rs=scaled([(a,b+1,g-1,d+1,f+1),(a,b+1,g-1,d+1,f)],False)
    L,M,R=sum(lv)+sum(ls),sum(mid),sum(rt)+sum(rs)
    if not L*R: return (L,M,R),None
    S=[0]*(2*len(K))
    tagged=[0]*len(S)
    endpoints=[0]*len(S)
    for r in range(len(K)):
        for z in range(len(K)):
            h=r+z
            S[h]+=mid[r]*mid[z]
            x=lv[r]*rt[z]
            total=(lv[r]+ls[r])*(rt[z]+rs[z])
            tagged[h]+=x
            tagged[h+1]+=total-x
            endpoints[h]+=total
    assert sum(S)==M*M and sum(tagged)==sum(endpoints)==L*R
    tagfail=next(((h,S[h],v) for h,v in enumerate(tagged) if S[h]<v),None)
    # Exact feasibility of flexible routing h -> {h,h+1}: greedily use
    # remaining center mass at h before borrowing from h+1.
    borrowed=0
    hallfail=None
    for h,v in enumerate(endpoints[:-1]):
        borrowed=max(0,v-(S[h]-borrowed))
        if borrowed>S[h+1]:
            hallfail=(h,borrowed,S[h+1])
            break
    return (L,M,R),(tagfail,hallfail)

P=(1,3,4,1,2,1)
for load,expect in [((0,7,2,2,5),(6,450,1800)),
                    ((1,7,2,3,6),(2646,9600,3080))]:
    tr,diagnostic=cross(P,load)
    assert tr==expect,(load,tr,expect)
    print("Ptolemy control",load,tr,diagnostic,flush=True)

# Exact load sampling from the actual monomial factors, conditional on i=m.
# Each monomial below is listed in (u,v,s,t,e)-load order.
Z0=(0,0,0,0,0)
U=(1,0,0,0,0); V=(0,1,0,0,0); S=(0,0,1,0,0); T=(0,0,0,1,0); E=(0,0,0,0,1)
def add(*qs): return tuple(map(sum,zip(*qs)))
J=(S,add(S,E),T)
Y=(add(E,S),add(E,U,S),add(E,V))
X=add(E,T,V)
factors=((Z0,U,V),Y,J,(Z0,E,V,add(V,E),*(add(U,j) for j in J)),
         (V,add(E,V),*J,*(add(U,j) for j in J)),(Z0,V,add(U,S),add(U,T)))
rng=Random(344910)
def draw(P,rep):
    A,m,n,B,c,F=P
    k=rng.randrange(min(m,n)+1)
    groups=zip((A,k,k,B,c,F),factors)
    items=[X]*(n-k)
    for count,group in groups:
        if rep%4==0:
            favored=rng.choice(group)
            group=group+(favored,)*8
        items.extend(rng.choices(group,k=count))
    return add(Z0,*items)

for P,draws in [((1,3,4,1,2,1),700),((12,17,19,4,5,3),220),
                ((22,28,21,6,8,2),160),((30,24,32,2,9,7),160),
                ((8,19,23,10,5,8),120),((40,61,53,4,9,3),100)]:
    counts=Counter()
    first={}
    best=None
    for load in sorted({draw(P,j) for j in range(draws)}):
        tr,diag=cross(P,load)
        L,M,R=tr
        if not L*R: continue
        counts["positive endpoints"]+=1
        ratio=Fraction(M*M,L*R)
        if best is None or ratio<best[0]: best=ratio,load,tcenter(P,P[1],load),tr
        if ratio<1:
            print("FULL REVERSAL",P,best,flush=True)
            raise SystemExit
        for name,failure in zip(("tagged","flexible"),diag):
            if failure:
                counts[name+" fails"]+=1
                first.setdefault(name,(load,failure,tr))
    print("powers",P,dict(counts),"minimum",best,"first obstructions",first,flush=True)
```
