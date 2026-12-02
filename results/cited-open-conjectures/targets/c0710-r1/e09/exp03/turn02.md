```python
from pathlib import Path
work = Path("/home/runner/work/_temp/w/ap70_ohe5ecj0")
src2 = r'''
from fractions import Fraction as F
from collections import Counter
from itertools import product

def addpt(e,P,Q):
    if P is None: return Q
    if Q is None: return P
    x,y=P; z,b=Q
    if x==z:
        if y==-b: return None
        m=F(sum((x-e[i])*(x-e[(i+1)%3]) for i in range(3)),2*y)
    else:
        m=F(b-y,z-x)
    h=m*m+sum(e)-x-z
    return h,m*(x-h)-y

def sq(n):
    return n>=0 and isqrt(n)**2==n

def sqrtQ(x):
    x=F(x)
    if sq(x.numerator) and sq(x.denominator):
        return F(isqrt(x.numerator),isqrt(x.denominator))

@lru_cache(None)
def finite_slopes(H):
    _,u,v,w=H
    # Skipping a shape never excludes a placement.
    if (u+v+w)%2: return None
    e=model(H); P=(0,u*v*w)
    T=addpt(e,P,P)
    if T[1] and T[0]!=0:
        U=addpt(e,T,T)
        if U[1] and U[0]!=T[0]: return None
    if rank_bound(H)!=0: return None
    G2={None,*((z,0) for z in e)}
    cyclic={None}; V=P
    while V not in cyclic:
        cyclic.add(V)
        assert len(cyclic)<=8
        V=addpt(e,V,P)
    G={addpt(e,V,W) for V in cyclic for W in G2}
    # Mazur with full rational 2-torsion: sizes 4,8,12,16.
    # An order-eight subgroup can grow only by halving an order-four point.
    if len(G)==8:
        extra=set()
        for V in G-G2:
            x,y=V
            rs=[sqrtQ(x-z) for z in e]
            if None in rs: continue
            for signs in product((-1,1),repeat=3):
                a,b,c=[s*r for s,r in zip(signs,rs)]
                if a*b*c!=-y: continue
                h=a*b+b*c+c*a
                W=(x+h,-y-(a+b+c)*h)
                assert addpt(e,W,W)==V
                extra.update(addpt(e,W,D) for D in G)
                break
        G.update(extra)
    assert len(G) in (8,12,16)
    return tuple(sorted({F(V[0],u*v*w) for V in G if V and V[0]>0}))

positive_checks={}
@lru_cache(None)
def forb(raw):
    g=gcd(*raw)
    H=tuple(z//g for z in raw)
    ts=finite_slopes(H)
    if ts is None: return False
    for t in ts:
        t/=g
        n,b=t.numerator,t.denominator
        s,q=b*b,n*b
        if not all(sq(s+q*j) for j in raw): continue
        lo=raw[-1]-69
        hits={j for j in range(lo,70) if sq(s+q*j)}
        best=max((sum(j in hits for j in range(k,k+70)),k) for k in range(lo,1))
        positive_checks[raw,t]=best
        if best[0]>=14:
            k=best[1]
            print("EXPLICIT WIN",70,q,s+k*q,sorted(j-k for j in hits if k<=j<k+70))
            return False
    return True

def rank_obstruct(I):
    for K in combinations(sorted(I),4):
        raw=tuple(x-K[0] for x in K)
        if forb(raw): return True
    return False

def join_bounds(H,d,l):
    # First unit hit j; first divisible anchor i=j+l.
    return max(0,-l),min(69-5*H[-1],69-l-25*d)

def runjoin():
    M=masks()
    L=[H for H in M if not lane_proof(H)]
    S=[H for H in L if not rank_obstruct(tuple(5*h for h in H))]
    print("span, raw, after good5, after all unit quartets",
          [(w,*(sum(h[-1]==w for h in seq) for seq in (M,L,S))) for w in (12,13)])
    J=[]; counts=Counter()
    for H in S:
        A=tuple(5*h for h in H)
        for d in (1,2):
            for l in range(5*H[-1]-69,70-25*d):
                if l%5==0: continue
                lo,hi=join_bounds(H,d,l)
                assert lo<=hi
                counts[d,"joined"]+=1
                counts[d,"placed"]+=hi-lo+1
                # Four-index product projections include triples from the unit
                # lane with either anchor. Rebasing at the least square makes
                # every such projection the split cubic used in finite_slopes.
                if rank_obstruct((*A,l,l+25*d)): continue
                counts[d,"survive"]+=1
                counts[d,"placed_survive"]+=hi-lo+1
                J.append((H,d,l))
    print("d, joins, unresolved joins, absolute placements, unresolved absolute placements",
          [(d,*(counts[d,k] for k in ("joined","survive","placed","placed_survive"))) for d in (1,2)])
    print("positive slope checks",len(positive_checks),
          "maxima",sorted(Counter(v[0] for v in positive_checks.values()).items()))
    print("remaining distinct masks",len({h for h,d,l in J}),"examples",J[:4])
    return J
'''
(work/"join.py").write_text(src2)
exec((work/"descent.py").read_text())
exec(src2)
J=runjoin()
import json
(work/"joins.json").write_text(json.dumps(J))
```
