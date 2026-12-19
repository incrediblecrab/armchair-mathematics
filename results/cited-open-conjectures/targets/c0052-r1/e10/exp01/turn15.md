```python
from math import comb, gcd
from fractions import Fraction as Q
from functools import lru_cache
from collections import defaultdict, Counter
from time import monotonic

# Degree 3: certify a whole interval in v=cos²(2theta) on which
# K<0<C, not just the value at the rational noncentral anchor.
# Accumulate lower bounds for all unproved suffixes of a given total
# size. Use the positive U=y²+z²,V=yz basis before taking envelopes.

def B(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def diffs(seq):
    while seq:
        yield seq[0]
        seq=[b-a for a,b in zip(seq,seq[1:])]

class Machine:
    def __init__(self,L):
        self.L=L
        self.states=[(s,k,j) for s in range(0,L+1,2)
                     for k in range(s//2+1) for j in range((L-s)//2+1)]
        self.idx={st:j for j,st in enumerate(self.states)}
        self.rows={(s,k):[self.idx[s,k,j] for j in range((L-s)//2+1)]
                   for s,k,j in self.states if not j}
        self.matrices={}
        self.tails={}

    def matrix(self,r):
        if r in self.matrices: return self.matrices[r]
        L=self.L
        M=[{} for st in self.states]
        for (s,k),ix in self.rows.items():
            n=len(ix)-1
            for u in range(min(r,n)+1):
                m=s+2*u
                beta=(k+r)%2
                if m<2*beta: continue
                dd=m//2-beta
                # Output coefficient of y^y z^(m-y), for y<=m/2,
                # from (y²+z²)^(s/2-k)(yz)^k. Split off a dependence.
                E0=[0]*(dd//2+1); E1=E0.copy()
                for l in range(s//2-k+1):
                    b=k+2*l; c=s-b; mass=comb(s//2-k,l)
                    for i in range(len(E0)):
                        y=2*i+beta; z=m-y
                        h=(b+r-y)//2; j=(c+r-z)//2
                        if min(h,j)<0: continue
                        Y=b+r-h; Z=c+r-j
                        V,v=B(Y,h),B(Y-1,h-1)
                        W,w=B(Z,j),B(Z-1,j-1)
                        E0[i]+=mass*(V*W-v*w)
                        E1[i]+=mass*(v*W+V*w+2*v*w)
                # Change the output coefficient array back to gamma.
                for ar in (E0,E1):
                    for i in range(len(ar)):
                        for h in range(i+1,len(ar)):
                            ar[h]-=ar[i]*B(dd-2*i,h-i)
                for i,(e0,e1) in enumerate(zip(E0,E1)):
                    if not (e0 or e1): continue
                    iy=self.rows[m,2*i+beta]
                    for j,col in enumerate(iy):
                        seq=[]
                        for a in range(n+1):
                            A=a+r-u
                            e=B(A,u)*e0-B(A-1,u-1)*e1
                            seq.append(e*B(A-u,j))
                        for g,t in enumerate(diffs(seq)):
                            assert t>=0
                            if t: M[ix[g]][col]=t
        M=tuple(tuple(row.items()) for row in M)
        self.matrices[r]=M
        return M

    def tail(self,H,eps):
        if (H,eps) in self.tails: return self.tails[H,eps]
        E=3*self.L//2
        mats=[self.matrix(2*h+eps) for h in range(H,H+E+2)]
        out=[[{} for _ in self.states] for g in range(E+2)]
        for row in range(len(self.states)):
            entries=[dict(m[row]) for m in mats]
            for col in set().union(*entries):
                for g,t in enumerate(diffs([e.get(col,0) for e in entries])):
                    if t: out[g][row][col]=t
        assert not any(out[-1])
        result=[tuple(tuple(row.items()) for row in M) for M in out[:-1]]
        self.tails[H,eps]=result
        return result

    @staticmethod
    def act(M,v):
        return tuple(sum(t*v[k] for k,t in row) for row in M)

    def good(self,v,par,n,N0,strict=True):
        # The evaluation is needed only for total output size >=N0.
        # For a nonempty prefix of size P, its x exponent at S is P+1-S.
        # Translate the Newton polynomial to its relevant half-line.
        if par==0 and n>=N0:
            val=sum(v[i] for i in self.rows[0,0][:2])
            if val < int(strict): return False
        for (s,k),ix in self.rows.items():
            if not s or k%2!=par: continue
            shift=max(0,N0-n+1-s)
            for j,i in enumerate(ix):
                x=v[i] if not shift else sum(v[g]*B(shift,t)
                                             for t,g in enumerate(ix[j:]))
                if x<0 or (strict and s==2 and j==0 and not x):
                    return False
        return True

    def form(self,beta,d,point,which,orient):
        den=point.denominator**d
        v=[]
        for s,k,h in self.states:
            val=0
            if s==self.L and k%2==beta and not h:
                j=(k-beta)//2
                ar=[0]*(d+1)
                for g in range(j+1):
                    ar[d-2*j+2*g]=2**(d-2*j)*comb(j,g)*(-1)**(j-g)
                if which=="C":
                    ar=[4*(((i+1)*(i+2)*ar[i+2] if i+2<len(ar) else 0)
                           -(i+beta)**2*x) for i,x in enumerate(ar)]
                val=sum(x*point**(i//2) for i,x in enumerate(ar) if x)
            z=den*val*orient
            assert int(z)==z
            v.append(int(z))
        return tuple(v)

    def solve(self,v,beta,N0,group,limit):
        # Exact safe rounding: normalise by a positive scalar, then
        # round DOWN coordinatewise before combining suffixes.
        # A lower bound in the Newton/gamma basis is a pointwise lower
        # bound; all future insertions preserve the latter comparison.
        bins=defaultdict(dict); bins[0][()]=v
        pruned=expanded=merged=0; high=0; start=monotonic()
        SCALE=1<<200
        for n in range(260):
            for key,vec in bins.pop(n,{}).items():
                par=(beta-n)%2
                expanded+=1
                if monotonic()-start>limit:
                    return ("timeout",n,expanded,merged)
                if self.good(vec,par,n,N0):
                    pruned+=1
                    continue
                for H in (16,32,64):
                    ok=True
                    for eps in (0,1):
                        for g,M in enumerate(self.tail(H,eps)):
                            if not self.good(self.act(M,vec),(par-eps)%2,
                                             n+2*H+eps,0,g==0):
                                ok=False; break
                        if not ok: break
                    if ok: break
                else:
                    return ("envelope too coarse",n,expanded,merged)
                high=max(high,2*H)
                for r in range(1,2*H):
                    w=self.act(self.matrix(r),vec); nn=n+r
                    if self.good(w,(par-r)%2,nn,N0):
                        pruned+=1
                        continue
                    # Keep a few most recently prepended parts separate
                    # if the one-envelope method is insufficient.
                    nk=((min(r,8),)+key)[:group]
                    m=max(map(abs,w))
                    assert m
                    w=tuple(x*SCALE//m for x in w)
                    if nk in bins[nn]:
                        w=tuple(map(min,w,bins[nn][nk]))
                        merged+=1
                    bins[nn][nk]=w
            if not bins:
                return ("proved",n,expanded,merged,pruned,high)
        return ("size limit",expanded,merged)

def run():
    start=monotonic()
    for b,left,right,N0 in ((0,Q(2,3),Q(4,5),12),(1,Q(9,20),Q(3,5),15)):
        for d in (3,4):
            machine=Machine(2*(d+b))
            tests=([("A",left,-1),("A",right,1)] if d==3 else
                   [(k,s,sign) for s in (left,right) for k,sign in (("K",-1),("C",1))])
            for which,s,sign in tests:
                v=machine.form(b,d,s,which,sign)
                for group in (0,1,2):
                    result=machine.solve(v,b,N0,group,18)
                    print("beta,degree,endpoint,form,group:",b,d,s,which,group,
                          "certificate:",result,flush=True)
                    if result[0]=="proved" or result[0]=="timeout": break
                if monotonic()-start>215: return
run()
```
