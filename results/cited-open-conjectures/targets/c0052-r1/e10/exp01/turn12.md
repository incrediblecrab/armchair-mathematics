```python
from math import comb, gcd
from functools import lru_cache
from collections import Counter
from time import monotonic

# Try to settle every noncentral anchor of degree 2, for ALL compositions.
# For reciprocal rows (a,b,a) and (c,e,e,c), the squared anchor and the
# noncentral squared root of the preceding angular cubic are respectively
# v=(b-2a)/(b+2a) and x=(e-3c)/(e+c).
# Seek one rational barrier v < p/q < x, with p/q < 6/(8+4*beta).
# Then 6+(1+beta)^2*x-(3+beta)^2*v > 0, and curvature/row is negative.
# Work backwards on suffixes. Prune once a signed functional is positive
# on every possible earlier prefix; handle arbitrarily large parts by
# exact Newton expansion in the part size at each branching point.

def B(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def primitive(v):
    g=gcd(*v)
    return tuple(x//g for x in v) if g>1 else tuple(v)

def difference_rows(xs):
    while xs:
        yield xs[0]
        xs=[v-u for u,v in zip(xs,xs[1:])]

class Adjoint:
    def __init__(self,L):
        self.L=L
        states=[(s,b,j) for s in range(0,L+1,2) for b in range(s//2+1)
                for j in range((L-s)//2+1)]
        self.states=states
        self.idx={z:k for k,z in enumerate(states)}
        self.active={p:[k for k,(s,b,j) in enumerate(states) if s and b%2==p]
                     for p in (0,1)}
        self.sole=[self.idx[2,p,0] for p in (0,1)]
        self.empty=[self.idx[0,0,0],self.idx[0,0,1]]

    @lru_cache(None)
    def matrix(self,r):
        states=self.states; idx=self.idx; L=self.L
        M=[{} for z in states]
        for s,b,jj in states:
            if jj: continue
            c=s-b; n=(L-s)//2
            for u in range(min(n,r)+1):
                S=s+2*u
                for y in range((b+r)%2,S+1,2):
                    z=S-y; h=(b+r-y)//2; k=(c+r-z)//2
                    if min(h,k)<0: continue
                    Y=b+r-h; Z=c+r-k
                    V,v=B(Y,h),B(Y-1,h-1)
                    W,w=B(Z,k),B(Z-1,k-1)
                    if not V*W: continue
                    e0=V*W-v*w; e1=v*W+V*w+2*v*w
                    for j in range((L-S)//2+1):
                        col=idx[S,min(y,z),j]
                        seq=[]
                        for a in range(n+1):
                            A=a+r-u
                            e=B(A,u)*e0-B(A-1,u-1)*e1
                            seq.append(e*B(A-u,j))
                        for g,t in enumerate(difference_rows(seq)):
                            if t:
                                row=M[idx[s,b,g]]
                                row[col]=row.get(col,0)+t
        return tuple(tuple(row.items()) for row in M)

    @lru_cache(None)
    def tail(self,H,par):
        degree=3*self.L//2
        mats=[self.matrix(2*h+par) for h in range(H,H+degree+2)]
        out=[[{} for _ in self.states] for g in range(degree+2)]
        for row in range(len(self.states)):
            entries=[dict(m[row]) for m in mats]
            for col in set().union(*entries):
                seq=[z.get(col,0) for z in entries]
                for g,t in enumerate(difference_rows(seq)):
                    if t: out[g][row][col]=t
        assert not any(out[-1])
        return [tuple(tuple(row.items()) for row in M) for M in out[:-1]]

    @staticmethod
    def apply(M,v):
        return tuple(sum(a*v[j] for j,a in row) for row in M)

    def good(self,v,par,strict):
        if any(v[k]<0 for k in self.active[par]): return False
        return not strict or v[self.sole[par]]>0

    def go(self,beta,degree,p,q,deadline):
        states=self.states; d=degree
        initial=[]
        for S,y,j in states:
            c=0
            if S==self.L and y%2==beta and j==0:
                i=(y-beta)//2
                if d==2: c=p+q if i==0 else p-q
                else: c=-3*q-p if i==0 else q-p
            initial.append(c)
        stack=[((),0,tuple(initial))]
        stat=Counter(); largest=0; deep=()
        while stack:
            suffix,n,v=stack.pop()
            par=(beta-n)%2
            if not par and n>=6:
                e=sum(v[k] for k in self.empty)
                if e<=0:
                    print("REACHABLE barrier failure (not a curvature failure)",
                          suffix,"beta",beta,"form degree",d,"evaluation",e,flush=True)
                    return
            if self.good(v,par,True):
                stat['pruned']+=1
                continue
            if len(suffix)>len(deep): deep=suffix
            stat['expanded']+=1
            if monotonic()>deadline or len(suffix)>40:
                print("partial",beta,d,dict(stat),"max unresolved depth",len(deep),
                      "example",deep,"pending",len(stack),flush=True)
                return
            # For a prepended large part r=2h+eps the coefficient of every
            # binom(a,j) below is polynomial in h once r>=2L. Indeed a
            # transition S -> S'=S+2u has (at most) u+S' powers of h
            # in its determinant and at most (L-S')/2 more from the old
            # functional. Thus degree <=3L/2, independently of suffix.
            for H in (16,32,64,128):
                ok=True
                for eps in (0,1):
                    par0=(par-eps)%2
                    for j,M in enumerate(self.tail(H,eps)):
                        w=self.apply(M,v)
                        if (not self.good(w,par0,j==0)
                            or (not par0 and sum(w[k] for k in self.empty)<(j==0))):
                            ok=False; break
                    if not ok: break
                if ok: break
            else:
                print("large-part barrier unresolved",beta,d,suffix,
                      "last threshold",H,flush=True)
                return
            largest=max(largest,2*H)
            stat['infinite tails']+=2
            for r in range(2*H-1,0,-1):
                w=primitive(self.apply(self.matrix(r),v))
                if self.good(w,(par-r)%2,True) and (
                        (par-r)%2 or n+r<6 or sum(w[k] for k in self.empty)>0):
                    stat['pruned']+=1
                else:
                    stack.append(((r,)+suffix,n+r,w))
        print("ALL compositions certified: beta",beta,"form degree",d,"barrier",(p,q),
              "counts",dict(stat),"max unresolved depth",len(deep),"example",deep,
              "max infinite-tail start",largest,flush=True)

start=monotonic()
for beta,p,q in ((0,2,3),(1,47,100)):
    for d in (2,3):
        Adjoint(2*(d+beta)).go(beta,d,p,q,min(start+230,monotonic()+66))
```
