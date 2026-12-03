```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb
import numpy as np
from scipy.spatial import ConvexHull
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
from fractions import Fraction
from math import lcm

@cache
def strips(O,r):
    return [tuple(x for x in I if x) for I in product(
        *(range(b,a+1) for a,b in zip(O,O[1:]+(0,)))) if sum(O)-sum(I)==r]

@cache
def edge(O,I):
    O,I=O+(0,)*(6-len(O)),I+(0,)*(6-len(I))
    f=Counter()
    for j in range(5):
        H,h=sum(a>j for a in O),sum(a>j for a in I)
        C=sum(a>j for a in (5,3,1))
        if H!=h:
            for b,w in enumerate((5,3,1)):
                if w>j:
                    f[w-j-1,H-2*b,C-b]+=1
                    f[w-j-1,H-2*b,C-b-1]-=1
        for R,H0,sgn in ((O,H,1),(I,h,-1)):
            for i,r in enumerate(R):
                if r>j:
                    sw=int(O[i]!=I[i] and H==h)
                    f[r-j-1+sw,H0-i-sw,C-1-i//2]+=sgn
    return {h:e for h,e in f.items() if e}

def mul(p,h):
    a,b,c=h
    r=Counter(p)
    for (i,j,l),v in p.items():
        r[i+a,j+b,l+c]-=v
    return {u:v for u,v in r.items() if v}

def divexact(p,h):
    rem=p.copy()
    res={}
    bounds=tuple(map(max,zip(*p)))
    for u in sorted(p):
        a,b,c=u
        v=rem.pop(u,0)
        while v:
            assert a<=bounds[0] and b<=bounds[1] and c<=bounds[2]
            res[a,b,c]=v
            a,b,c=a+h[0],b+h[1],c+h[2]
            v+=rem.pop((a,b,c),0)
    assert not rem
    return res

def family():
    O=(5,5,3,3,1,1)
    paths=[]
    for a,b,w in ((4,3,(1,0)),(4,4,(-1,0)),(5,4,(1,1)),
                  (5,2,(-1,1)),(5,3,(0,-1)),(5,5,(0,-1))):
        for I in strips(O,a):
            for J in strips(I,b):
                ex=Counter(edge(O,I))
                ex.update(edge(I,J))
                paths.append((sum(comb(r,2) for r in J)-10,w,ex))
    keys=sorted(set().union(*(ex.keys() for _,_,ex in paths)))
    common={h:min(ex[h] for _,_,ex in paths) for h in keys}
    total=Counter()
    for shift,(w0,w1),ex in paths:
        p={(0,0,0):1}
        for h in keys:
            for _ in range(ex[h]-common[h]):
                p=mul(p,h)
        for (i,j,l),v in p.items():
            total[i+shift,j,l]+=w0*v
            total[i+shift,j+1,l]+=w1*v
    p={u:v for u,v in total.items() if v}
    for h,e in common.items():
        for _ in range(e):
            p=mul(p,h)
    for h,e in common.items():
        for _ in range(-e):
            p=divexact(p,h)
    return p

F=family()
print("F",len(F),tuple(map(min,zip(*F))),tuple(map(max,zip(*F))),flush=True)
triples=[(a,b,7-a-b) for a in range(8) for b in range(8-a)]

def attempt(k0,x0):
    # q=t^k=t^k0*u and v=t^x=t^x0*w. Seek an exact positive
    # decomposition into translated products of seven unit differences.
    P={(i,j+i*k0+l*x0,l):v for (i,j,l),v in F.items()}
    jet={h:-sum(v*comb(i,h[0])*comb(j,h[1])*comb(l,h[2])
                for (i,j,l),v in P.items()) for h in triples}
    print("base",k0,x0,"negative jet",[(h,v) for h,v in jet.items() if v<0],
          "nonzero jet",[(h,v) for h,v in jet.items() if v],flush=True)
    if min(jet.values())<0:
        return False
    # Floating point only selects a candidate basis. Accept only if every
    # single coefficient is verified by an exact rational identity below.
    pts=np.array(list(P))
    H=ConvexHull(pts).equations
    normals,offset=H[:,:3],H[:,3]
    lo,hi=pts.min(axis=0),pts.max(axis=0)
    pts=np.array(list(product(*(range(a,b+1) for a,b in zip(lo,hi)))))
    pts=pts[(pts@normals.T+offset<=1e-7).all(axis=1)]
    keys=[tuple(map(int,u)) for u in pts]
    index={u:i for i,u in enumerate(keys)}
    rhs=np.array([P.get(u,0) for u in keys])
    rix,cix,vs=[],[],[]
    cols=[]
    basis={}
    for h in triples:
        if not jet[h]:
            continue
        a,b,c=h
        basis[h]=[((i,j,l),(-1)**(i+j+l)*comb(a,i)*comb(b,j)*comb(c,l))
                  for i,j,l in product(range(a+1),range(b+1),range(c+1))]
        valid=pts[(pts@normals.T+offset+np.maximum(normals,0)@h<=1e-7).all(axis=1)]
        for t in valid:
            u=tuple(map(int,t))
            col=len(cols)
            cols.append((u,h))
            for (i,j,l),v in basis[h]:
                rix.append(index[u[0]+i,u[1]+j,u[2]+l])
                cix.append(col)
                vs.append(v)
    print("LP",len(keys),len(cols),len(vs),flush=True)
    M=coo_matrix((vs,(rix,cix)),shape=(len(keys),len(cols))).tocsc()
    # Sparse solution, with low-order deterministic cost to avoid degeneracy.
    cost=np.random.default_rng(815).uniform(1,1.1,len(cols))
    sol=linprog(cost,A_eq=M,b_eq=rhs,method="highs",
                options={"time_limit":36.0})
    print("solver",sol.status,sol.message,flush=True)
    if sol.x is None:
        return False
    for denom in (1,100,100000):
        out=Counter()
        used=[]
        for ((u,h),val) in zip(cols,sol.x):
            if val<1e-8:
                continue
            c=Fraction(float(val)).limit_denominator(denom)
            if c<=0:
                continue
            used.append((u,h,c))
            for d,m in basis[h]:
                out[tuple(x+y for x,y in zip(u,d))]+=m*c
        if {u:v for u,v in out.items() if v}==P:
            import hashlib
            print("EXACT POSITIVE CERTIFICATE",k0,x0,len(used),
                  lcm(*(c.denominator for _,_,c in used)),
                  hashlib.sha256(repr(used).encode()).hexdigest(),flush=True)
            print("orders and counts",dict(Counter(h for _,h,c in used)),flush=True)
            return True
    print("No rational certificate recovered",flush=True)
    return False

for k0,x0 in ((0,0),(1,0),(1,1),(2,2)):
    if attempt(k0,x0):
        break
```
