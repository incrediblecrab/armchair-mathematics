```python
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from collections import Counter, defaultdict
from math import gcd, isqrt, prod
from sympy import factorint

# Recover oriented four-index cuts, including nonsymmetric curves on
# which the torsion permits one sign of the progression but not the other.
@lru_cache(None)
def primef(n):
    return tuple(map(int,factorint(abs(n))))

def insert(basis,v):
    while v:
        k=v.bit_length()-1
        if k not in basis:
            basis[k]=v
            return
        v^=basis[k]

def localclass(n,p):
    assert n
    if not p: return int(n<0)
    v=0
    while n%p==0:
        n//=p
        v^=1
    if p==2:
        return v | {1:0,3:6,5:4,7:2}[n%8]
    return v | (2*int(pow(n%p,(p-1)//2,p)!=1))

def selmer_dim(roots):
    disc=prod(x-y for x,y in combinations(roots,2))
    ps=primef(2*disc)
    gs=(-1,)+ps
    n=len(gs)
    eq={}
    for p in (0,)+ps:
        k=1 if p==0 else 3 if p==2 else 2
        loc={}
        def sample(x):
            v=[x-r for r in roots]
            if 0 in v:
                j=v.index(0)
                v[j]=prod(w for w in v if w)
            elif localclass(prod(v),p):
                return
            insert(loc,localclass(v[0],p) | (localclass(v[1],p)<<k))
        for r in roots: sample(r)
        if p and len(loc)<k:
            # E(Q_p)/2E(Q_p) has dimension 2 for odd p and 3 for p=2.
            # Stop only once independent actual local points span it.
            m=1
            for _ in range(24):
                for r in roots:
                    for u in (range(1,32,2) if p==2 else range(1,p)):
                        sample(r+m*u)
                        if len(loc)==k: break
                    if len(loc)==k: break
                if len(loc)==k: break
                m*=p
        assert len(loc)==k, (roots,p,loc)
        codes=[localclass(g,p) for g in gs]
        for c in range(1,1<<(2*k)):
            if any((v&c).bit_count()%2 for v in loc.values()): continue
            row=sum(((v&c).bit_count()%2)<<j for j,v in enumerate(codes))
            row|=sum((((v<<k)&c).bit_count()%2)<<(j+n) for j,v in enumerate(codes))
            insert(eq,row)
    return 2*n-len(eq)

def add(P,Q,roots):
    if P is None: return Q
    if Q is None: return P
    x,y=P; w,v=Q
    if x==w and y==-v: return None
    if x==w:
        m=sum((x-r)*(x-s) for r,s in combinations(roots,2))/(2*y)
    else:
        m=(v-y)/(w-x)
    xx=m*m+sum(roots)-x-w
    return xx,m*(x-xx)-y

def fsqrt(z):
    if z<0: return None
    a,b=isqrt(z.numerator),isqrt(z.denominator)
    return F(a,b) if a*a==z.numerator and b*b==z.denominator else None

def rankzero_signs(s,roots,P,order):
    two=[None]+[(F(r),F(0)) for r in roots]
    tors=set(two)
    R=P
    while R not in two:
        tors.update(add(R,Q,roots) for Q in two)
        R=add(R,P,roots)
    if order==4:
        # By Mazur, only Z/2 x Z/8 could make this subgroup larger.
        for Q in tuple(tors):
            if Q in two: continue
            x,y=Q
            rs=[fsqrt(x-r) for r in roots]
            if None in rs: continue
            for signs in product((-1,1),repeat=3):
                v=[a*b for a,b in zip(rs,signs)]
                if prod(v)!=-y: continue
                b=sum(a*c for a,c in combinations(v,2))
                W=x+b,-y-sum(v)*b
                assert add(W,W,roots)==Q
                tors.add(W)
    assert len(tors) in (8,12,16)
    _,i,j,k=s
    ts={F(0)}|{-F(i*j*k)/Q[0] for Q in tors if Q and Q[0]}
    signs=set()
    for t in ts:
        v=[t.denominator*l-t.numerator for l in s]
        c=next(x for x in v if x)
        if all(c*x>=0 and isqrt(c*x)**2==c*x for x in v):
            signs.add(1 if c>0 else -1)
    return signs

cuts=set()
stats=Counter()
for i,j,k in combinations(range(1,57),3):
    s=(0,i,j,k); rev=(0,k-j,k-i,k)
    if gcd(i,j,k)!=1 or s>rev: continue
    roots=(-j*k,-i*k,-i*j)
    P=(F(0),F(i*j*k))
    # With full rational two-torsion, Mazur allows only 3,4,6,8
    # as orders of a torsion point with nonzero y.
    R=add(P,P,roots)
    order=0
    if R==(P[0],-P[1]): order=3
    elif R[1]==0: order=4
    else:
        U=add(R,P,roots)
        if U[1]==0: order=6
        elif add(R,R,roots)[1]==0: order=8
    if not order: continue
    dim=selmer_dim(roots)
    stats[order,dim]+=1
    if dim!=2: continue
    signs=rankzero_signs(s,roots,P,order)
    if 1 not in signs: cuts.add(s)
    if -1 not in signs: cuts.add(rev)

def weight(s): return sum(57-g*s[-1] for g in range(1,56//s[-1]+1))
sym=defaultdict(int)
other=[]
for _,i,j,k in sorted(cuts):
    if i+j==k: sym[k]|=1<<i
    else: other.append((i,j,k))
print("Primitive curves by (order at infinity, full 2-Selmer dimension):",sorted(stats.items()))
print("Certified oriented four-cuts, primitive / all placements:",
      len(cuts),sum(map(weight,cuts)),"old placement count:",9119)
print("Symmetric four-cut bit masks, bit i for (0,i,k-i,k), k=0..56:")
print([sym[k] for k in range(57)])
print("Nonsymmetric oriented four-cuts, encoded (i,j,k):",other)
targets=[(0,2,9,10,27,34),(0,3,5,27,30,35),(0,10,15,18,25,42),
         (0,16,17,18,25,50),(0,18,25,26,27,50)]
for s in targets:
    for v in (s,tuple(s[-1]-x for x in reversed(s))):
        internal=[]
        for w in combinations(v,4):
            u=[x-w[0] for x in w]; g=gcd(*u)
            if tuple(x//g for x in u) in cuts: internal.append(w)
        print("oriented seed / certified internal four-cuts:",v,internal)
```
