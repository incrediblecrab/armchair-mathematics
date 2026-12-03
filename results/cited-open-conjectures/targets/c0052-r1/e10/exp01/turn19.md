```python
from math import comb, gcd
from fractions import Fraction as Q
from functools import lru_cache
from collections import defaultdict, Counter
from time import monotonic
import numpy as np

# Degree four: two distinct noncentral squared anchors. Certify the
# signs using three rational cuts in v=cos²(2 theta). The preceding
# angular quintic and its curvature are both s times quadratics in v.
def B(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def diff(seq):
    while seq:
        yield seq[0]
        seq=[b-a for a,b in zip(seq,seq[1:])]

class Machine:
    def __init__(self,b):
        self.b=b
        L=self.L=2*(5+b)
        self.st=[(s,k,j) for s in range(0,L+1,2) for k in range(s//2+1)
                 for j in range((L-s)//2+1)]
        ix={z:i for i,z in enumerate(self.st)}
        self.rows={(s,k):tuple(ix[s,k,j] for j in range((L-s)//2+1))
                   for s,k,j in self.st if not j}
        self.active={p:[(s,ids) for (s,k),ids in self.rows.items()
                        if s and k%2==p] for p in (0,1)}
        self.empty=self.rows[0,0][:2]

    @lru_cache(None)
    def mat(self,r):
        M=[{} for z in self.st]
        for (s,k),ix in self.rows.items():
            n=len(ix)-1
            for u in range(min(r,n)+1):
                m=s+2*u; beta=(k+r)%2; d=m//2-beta
                if d<0: continue
                E=[0]*(d//2+1); T=E.copy()
                for l in range(s//2-k+1):
                    b=k+2*l; c=s-b; mass=comb(s//2-k,l)
                    for i in range(len(E)):
                        y=2*i+beta; z=m-y
                        h=(b+r-y)//2; j=(c+r-z)//2
                        if min(h,j)<0: continue
                        Y=b+r-h; Z=c+r-j
                        V,v=B(Y,h),B(Y-1,h-1); W,w=B(Z,j),B(Z-1,j-1)
                        E[i]+=mass*(V*W-v*w)
                        T[i]+=mass*(v*W+V*w+2*v*w)
                for ar in (E,T):
                    for i in range(len(ar)):
                        for h in range(i+1,len(ar)):
                            ar[h]-=ar[i]*B(d-2*i,h-i)
                for i,(e,t) in enumerate(zip(E,T)):
                    if not (e or t): continue
                    for j,col in enumerate(self.rows[m,2*i+beta]):
                        seq=[(B(a+r-u,u)*e-B(a+r-u-1,u-1)*t)*B(a+r-2*u,j)
                             for a in range(n+1)]
                        for g,w in enumerate(diff(seq)):
                            assert w>=0
                            if w: M[ix[g]][col]=w
        return tuple(tuple(z.items()) for z in M)

    @lru_cache(None)
    def tail(self,H,eps):
        # Entries are polynomials in h for r=2h+eps >=2L:
        # degrees <=u+m+(L-m)/2 <=3L/2.
        deg=3*self.L//2
        mats=[self.mat(2*h+eps) for h in range(H,H+deg+2)]
        out=[[{} for _ in self.st] for _ in range(deg+2)]
        for k in range(len(self.st)):
            rr=[dict(M[k]) for M in mats]
            for col in set().union(*rr):
                for j,t in enumerate(diff([z.get(col,0) for z in rr])):
                    if t: out[j][k][col]=t
        assert not any(out[-1])
        return [tuple(tuple(z.items()) for z in M) for M in out[:-1]]

    @staticmethod
    def act(M,v):
        return tuple(sum(t*v[k] for k,t in row) for row in M)

    def form(self,d,cur,point,sign):
        p=self.b; den=point.denominator**d
        v=[]
        for s,k,h in self.st:
            val=0
            if s==2*(d+p) and k%2==p and not h:
                j=(k-p)//2
                ar=[0]*(d+1)
                for g in range(j+1):
                    ar[d-2*j+2*g]=2**(d-2*j)*B(j,g)*(-1)**(j-g)
                if cur:
                    ar=[4*(((i+1)*(i+2)*ar[i+2] if i+2<len(ar) else 0)
                           -(i+p)**2*x) for i,x in enumerate(ar)]
                val=sum(x*point**(i//2) for i,x in enumerate(ar) if x)
            z=sign*den*val
            assert int(z)==z
            v.append(int(z))
        g=gcd(*v)
        return tuple(x//g for x in v)

    def good(self,v,n,N,fixed,strict=True):
        par=(self.b-n)%2
        if not par and (n==N if fixed else n>=N):
            if sum(v[i] for i in self.empty)<int(strict): return False
            if fixed: return True
        for s,ix in self.active[par]:
            if fixed:
                a=N-n+1-s
                if a<0: continue
                ev=sum(v[g]*B(a,t) for t,g in enumerate(ix))
                if ev<int(strict and s==2): return False
            else:
                a=max(0,N-n+1-s)
                for j,i in enumerate(ix):
                    ev=v[i] if not a else sum(v[g]*B(a,t) for t,g in enumerate(ix[j:]))
                    if ev<int(strict and s==2 and not j): return False
        return True

    def prove(self,v,N,fixed,group,deadline):
        bins={0:{():v}}; expanded=merged=0; maxH=0
        scale=1<<240
        while bins:
            n=min(bins)
            for key,vec in bins.pop(n).items():
                if self.good(vec,n,N,fixed): continue
                if monotonic()>deadline: return ("timeout",expanded,merged)
                if fixed and n==N: return ("no envelope",expanded,merged)
                if n>180: return ("size cap",expanded,merged)
                expanded+=1
                if fixed:
                    cap=N-n+1
                else:
                    for H in (16,32,64):
                        ok=True
                        for eps in (0,1):
                            nn=n+2*H+eps
                            for j,M in enumerate(self.tail(H,eps)):
                                if not self.good(self.act(M,vec),nn,0,False,j==0):
                                    ok=False; break
                            if not ok: break
                        if ok: break
                    else: return ("no tail",expanded,merged)
                    maxH=max(maxH,H); cap=2*H
                for r in range(1,cap):
                    nn=n+r; w=self.act(self.mat(r),vec)
                    if self.good(w,nn,N,fixed): continue
                    nk=((min(r,10),)+key)[:group]
                    m=max(map(abs,w))
                    if not m: return ("zero envelope",expanded,merged)
                    # All adjoint coordinates correspond to a positive
                    # gamma monomial times binom(x exponent,j).
                    w=tuple(x*scale//m for x in w)
                    bucket=bins.setdefault(nn,{})
                    if nk in bucket:
                        w=tuple(map(min,w,bucket[nk])); merged+=1
                    bucket[nk]=w
        return ("proved",expanded,merged,2*maxH)

    def kernels(self,p):
        w=[int(j in self.empty) for j in range(len(self.st))]
        for r in p:
            W=[0]*len(w)
            for mass,line in zip(w,self.mat(r)):
                if mass:
                    for j,c in line: W[j]+=mass*c
            w=W
        out=[]
        for d,cur in ((4,False),(5,False),(5,True)):
            ar=[0]*(d+1)
            for j in range(d//2+1):
                mass=w[self.rows[2*(d+self.b),2*j+self.b][0]]
                for g in range(j+1):
                    ar[d-2*j+2*g]+=mass*2**(d-2*j)*B(j,g)*(-1)**(j-g)
            if cur:
                ar=[4*(((i+1)*(i+2)*ar[i+2] if i+2<len(ar) else 0)
                        -(i+self.b)**2*x) for i,x in enumerate(ar)]
            out.append(ar[d%2::2])
        return out

    def propose(self,N):
        pats=[(N,),(1,)*N,(2,)*(N//2)+(1,)*(N%2),
              (N//2,N-N//2),(N//2,)+(1,)*(N-N//2),
              (1,)*(N//2)+(N-N//2,), (3,N-5,2)]
        cuts=[]
        for p in pats:
            roots=[]
            for ar in self.kernels(p):
                # Floats only propose rationals, never certify anything.
                pair=sorted(np.roots([c/ar[-1] for c in ar[::-1]]))
                assert len(pair)==2 and all(np.isreal(x) and 0<x<1 for x in pair)
                roots.append(pair)
            a,k,c=roots
            cuts.append(((a[0],min(k[0],c[0])),(max(k[0],c[0]),a[1]),
                         (a[1],min(k[1],c[1]))))
        ans=[]
        for data in zip(*cuts):
            l=max(x for x,y in data); r=min(y for x,y in data)
            if l>=r: return None
            ans.append(Q(round((l+r)*8192),16384))
        return ans

    def certify(self,N,fixed,points,deadline):
        exp=mer=hi=0
        for j,s in enumerate(points):
            # A(0)>0 by the top gamma support. K(1)>0>C(1) by the
            # positive constant and linear coefficients of the row.
            # K/s and -C/s must have signs +,-,- on these three cuts.
            for d,cur,orient in ((4,False,(-1,-1,1)[j]),
                                 (5,False,(1,-1,-1)[j]),
                                 (5,True,(-1,1,1)[j])):
                v=self.form(d,cur,s,orient)
                for group in (0,1,2):
                    res=self.prove(v,N,fixed,group,deadline)
                    if res[0] in ("proved","timeout"): break
                if res[0]!="proved": return (res[0],j,d,cur,res[1:])
                exp+=res[1];mer+=res[2];hi=max(hi,res[3])
        return ("proved",exp,mer,hi)

def run():
    # Aggregate the independently verified small search counts and
    # print an explicit exact noncentral example for the report.
    pairs=sum(2**(n-1)*max(0,n//2-1) for n in range(1,16))
    anchors=sum(2**(n-1)*sum(range(1,n//2)) for n in range(1,16))
    z=Q(17,21)
    K=37-194*z+165*z*z; C=-1552+11024*z-10560*z*z
    print("exhaustive through 15: compositions, pairs, anchors",32767,pairs,anchors,
          "; (8) at s²=17/21: K,C,C/K",K,C,C/K,flush=True)
    start=monotonic(); deadline=start+240
    machines=[Machine(0),Machine(1)]
    for b,T in enumerate(machines):
        mesh=((Q(1,4),Q(3,5),Q(7,8)) if not b else (Q(1,6),Q(1,2),Q(7,10)))
        res=T.certify(32+b,False,mesh,min(deadline,monotonic()+65))
        print("all sizes N >=",32+b,"beta",b,"cuts",mesh,
              "result, expanded, merged, max tail start",res,flush=True)
    for N in range(18,32):
        if monotonic()>deadline: break
        T=machines[N%2]; mesh=T.propose(N)
        res=T.certify(N,True,mesh,min(deadline,monotonic()+12)) if mesh else ("no common cuts",)
        print("exact size",N,"all compositions","cuts",mesh,"certificate",res,flush=True)
run()
```
