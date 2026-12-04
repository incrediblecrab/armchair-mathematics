```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
from functools import reduce
from math import gcd, lcm, comb
import numpy as np

def rot(p):
    u,v = p
    return -v,u-v

def orb(p):
    return p,rot(p),rot(rot(p))

def det(p,q):
    return p[0]*q[1]-p[1]*q[0]

box = sorted(set(product(range(-2,3), repeat=2))-{(0,0)})
reps = sorted({min(set(orb(p)).intersection(box)) for p in box})
allv = {v for p in reps for v in orb(p)}
D = lcm(*(abs(det(p,q)) for p in allv for q in allv if det(p,q)))
print("triangle representatives:", reps, "common denominator:", D, flush=True)

def redundant(H, row, other):
    h,p = row
    k,q = other
    num,den = (h,k) if h<k else (H-h,H-k)
    tri = orb(q)
    for a,b in zip(tri,tri[1:]+tri[:1]):
        edge = b[0]-a[0], b[1]-a[1]
        if den*det(edge,p) < -num*det(a,b):
            return False
    return True

def key(rows, sign=1, swap=False):
    return tuple((h,min(orb((sign*v,sign*u) if swap else (sign*u,sign*v))))
                 for h,(u,v) in rows)

def factors(H):
    raw, iso = set(), {}
    for h,k in combinations(range(H+1),2):
        for p,q in product(reps,repeat=2):
            rows = ((h,p),(k,q))
            live = tuple(r for i,r in enumerate(rows) if not redundant(H,r,rows[1-i]))
            raw.add(key(live))
            canon = min(key(live,s,w) for s in (-1,1) for w in (False,True))
            iso.setdefault(canon,rows)
    return raw,iso

def directions(H, rows):
    # Supporting planes of the 3-dimensional factor, restricted to J.
    V = [(0,0,0),(H,0,0)]+[(h,*v) for h,p in rows for v in orb(p)]
    out = {(0,1),(1,0),(1,1)}
    for p,q,r in combinations(V,3):
        x,y,z = (q[i]-p[i] for i in range(3))
        X,Y,Z = (r[i]-p[i] for i in range(3))
        n = (y*Z-z*Y,z*X-x*Z,x*Y-y*X)
        if not any(n):
            continue
        a = -sum(c*d for c,d in zip(n,p))
        vals = [a+sum(c*d for c,d in zip(n,v)) for v in V]
        b = a+n[0]*H
        if max(vals)<=0:
            a,b = -a,-b
        elif min(vals)<0:
            continue
        g = gcd(a,b)
        if g:
            assert min(a,b)>=0
            out.add((a//g,b//g))
    return out

class Factor:
    def __init__(self,H,rows,example):
        self.rows,self.example = rows,example
        self.dirs = directions(H,rows)
        V = [(h,v) for h,p in rows for v in orb(p)]
        R = 4*max(abs(c) for _,v in V for c in v)
        pts = [p for p in product(range(-R,R+1),repeat=2) if p==min(orb(p))]
        x,y = np.array(pts,dtype=np.int64).T
        weights = 1+2*((x!=0)|(y!=0))
        choices = []
        for (h,p),(k,q) in combinations(V,2):
            d = det(p,q)
            if not d:
                continue
            L = (x*q[1]-y*q[0])*(D//d)
            U = (p[0]*y-p[1]*x)*(D//d)
            choices.append(((L>=0)&(U>=0), (H-h)*L+(H-k)*U, h*L+k*U))
        def evaluate(ab):
            a,b = ab
            return np.minimum.reduce([np.where(ok,a*l+b*u,2**55)
                                      for ok,l,u in choices])
        # Each column is D times the minimum cost of realizing a plane point.
        dirs = sorted(self.dirs)
        F = np.column_stack([evaluate(ab) for ab in dirs])
        j = dirs.index((1,1))
        keep = F[:,j]<=4*H*D
        distinct,inv = np.unique(F[keep],axis=0,return_inverse=True)
        w = np.zeros(len(distinct),dtype=np.int64)
        np.add.at(w,inv.ravel(),weights[keep])
        ix = np.argsort(distinct[:,j])
        self.w = w[ix]
        self.f = {ab:distinct[ix,i] for i,ab in enumerate(dirs)}
        assert self.w[0]==1 and all(v[0]==0 for v in self.f.values())
        self.length = [np.searchsorted(self.f[1,1],m*H*D,side="right")
                       for m in range(5)]
        self.order = sorted(dirs,key=lambda ab:ab[1]/sum(ab))

    def cost(self,ab):
        if ab not in self.f:
            # Between consecutive facet directions the same adjacent plane
            # rays give the optimal conic decomposition, hence linear cost.
            for p,q in zip(self.order,self.order[1:]):
                i,j,d = det(ab,q),det(p,ab),det(p,q)
                if i>=0 and j>=0:
                    num = i*self.f[p]+j*self.f[q]
                    assert np.all(num%d==0)
                    self.f[ab] = num//d
                    break
        return self.f[ab]

def fixed_counts(H,A,B):
    dirs = [(a,b,A.cost((a,b)),B.cost((a,b)))
            for a,b in sorted(A.dirs|B.dirs) if a!=b]
    N = [[1],[1],[1],[1]]
    for m in range(1,5):
        n,k = A.length[m],B.length[m]
        ok = A.f[1,1][:n,None]+B.f[1,1][:k]<=D*m*H
        lo,hi = 0,m*H
        for a,b,fa,fb in dirs:
            slack = a*D*m*H-fa[:n,None]-fb[:k]
            if a<b:
                lo = np.maximum(lo,-(slack//(D*(b-a))))
            else:
                hi = np.minimum(hi,slack//(D*(a-b)))
        count = np.maximum(0,hi-lo+1)*ok
        wa,wb = A.w[:n],B.w[:k]
        vals = (wa@count@wb,wa@count[:,0],count[0,:]@wb,count[0,0])
        assert vals[-1]==m*H+1
        for ns,v in zip(N,vals):
            ns.append(int(v))
    return N

def hstar(N,d):
    return np.convolve(N,[(-1)**i*comb(d+1,i) for i in range(d+2)])[:5]

def target(N):
    p,a,b,j = (hstar(ns,d) for ns,d in zip(N,(5,3,3,1)))
    assert a[4]==b[4]==0 and not any(j[2:])
    v = p-np.convolve(a+b,[1,1,1])[:5]+np.convolve(j,[1,2,3,2,1])[:5]
    assert np.all(v%9==0)
    return tuple(map(int,v[2:5]//9))

for H in (1,2,3):
    raw,iso = factors(H)
    fs = [Factor(H,rows,example) for rows,example in iso.items()]
    print("H, distinct literal hulls, plane-symmetry classes:",H,len(raw),len(fs),flush=True)
    stats = [Counter() for _ in range(3)]
    bothlive = [Counter() for _ in range(3)]
    near = None
    neg = 0
    for A,B in combinations_with_replacement(fs,2):
        N = fixed_counts(H,A,B)
        mu = target(N)
        for i,v in enumerate(mu):
            stats[i][v]+=1
            if len(A.rows)==len(B.rows)==2:
                bothlive[i][v]+=1
        if min(mu)<0:
            neg+=1
            if neg<=3:
                print("NEGATIVE",H,A.example,B.example,mu,N,flush=True)
        if len(A.rows)==len(B.rows)==2:
            score = (sum(mu),mu)
            if near is None or score<near[0]:
                near = (score,A.example,B.example,N)
    for name,S in (("all",stats),("two exposed orbits each",bothlive)):
        print(name,"pairs",sum(S[0].values()),
              "(min,max,zeros,negative) by degree",
              [(min(c),max(c),c[0],sum(n for v,n in c.items() if v<0)) for c in S],
              flush=True)
    print("least total with two exposed orbits each (score, A, B, counts P,A,B,J):",
          near,"negative pairs:",neg,flush=True)
```
