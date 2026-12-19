```python
from itertools import combinations
from functools import reduce, lru_cache
from operator import xor
from fractions import Fraction as F
from collections import Counter, defaultdict
from math import gcd, prod, isqrt
from sympy import primerange
import numpy as np

# Are the benchmark clusters missed merely because of loose descent bounds,
# or are their six-hit Jacobians provably outside classical Chabauty's range?
# Also test the 24 high-coverage classes skipped for rank in turn 7.
high = [
(0,1,2,3,6,7),(0,2,4,5,8,12),(0,1,2,3,8,10),(0,1,3,5,6,8),
(0,2,3,5,8,10),(0,2,3,4,7,10),(0,1,2,3,7,11),(0,1,4,7,10,12),
(0,2,3,4,9,12),(0,1,2,4,7,8),(0,2,3,5,9,12),(0,1,3,4,10,13),
(0,3,4,5,7,10),(0,1,6,7,8,12),(0,2,5,6,11,14),(0,1,5,7,9,11),
(0,1,2,3,5,8),(0,1,3,4,6,8),(0,1,2,5,8,9),(0,1,2,3,5,10),
(0,3,5,6,8,12),(0,1,3,4,8,9),(0,2,3,4,7,9),(0,1,2,6,10,14)]
@lru_cache(None)
def sf(z):
    assert z
    out=-1 if z<0 else 1
    z=abs(z)
    for p in (2,3,5,7,11,13,17,19,23):
        while z%(p*p)==0: z//=p*p
    return out*z
def model(H):
    keys=[]
    for A in (H,H[::-1]):
        for i in range(6):
            J=A[i:]+A[:i]; a,b,c=J[:3]; u=b-c; v=b-a
            twist=sf(u*(a-c)*v*prod(h-c for h in H if h!=c))
            keys.append(tuple(F(u*(h-a),v*(h-c)) for h in J[3:])+(twist,))
    return min(keys)
hits=tuple(i for i in range(57) if isqrt(1+24*i)**2==1+24*i)
controls=set(); seeds={}; cluster={}
for S in combinations(hits,7):
    if S[-1]-S[0]>28: continue
    P=tuple(h-S[0] for h in S); keys=[]
    for A in combinations(S,6):
        H=tuple(h-A[0] for h in A); key=model(H); keys.append(key)
        candidate=(H,F(24,1+24*A[0]))
        if key not in seeds or candidate<seeds[key]: seeds[key]=candidate
        controls.add(key)
    cluster[P]=tuple(keys)
assert len(cluster)==36 and len(controls)==84
for H in high: seeds.setdefault(model(H),(H,None))

def trim(a):
    while a and not a[-1]: a.pop()
    return tuple(a)
class Jac:
    O=((1,),())
    def __init__(self,H,p):
        self.p=p; self.f=(1,)
        for h in H[1:]: self.f=self.mul(self.f,(1,h%p))
    def plus(self,a,b,s=1):
        return trim([((a[i] if i<len(a) else 0)+s*(b[i] if i<len(b) else 0))%self.p
                     for i in range(max(len(a),len(b)))])
    def mul(self,a,b):
        if not a or not b: return ()
        t=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): t[i+j]+=x*y
        return trim([x%self.p for x in t])
    def div(self,a,b):
        assert b
        p=self.p; a=list(a); s=pow(b[-1],-1,p)
        q=[0]*max(0,len(a)-len(b)+1)
        while len(a)>=len(b):
            k=len(a)-len(b); v=a[-1]*s%p; q[k]=v
            for j,u in enumerate(b): a[j+k]=(a[j+k]-v*u)%p
            while a and not a[-1]: a.pop()
        return tuple(q),tuple(a)
    def exact(self,a,b):
        q,r=self.div(a,b); assert not r
        return q
    def eg(self,a,b):
        s,t=(1,),(); u,v=(),(1,)
        while b:
            q,r=self.div(a,b); a,b=b,r
            s,t=t,self.plus(s,self.mul(q,t),-1)
            u,v=v,self.plus(u,self.mul(q,v),-1)
        k=(pow(a[-1],-1,self.p),)
        return tuple(self.mul(z,k) for z in (a,s,u))
    def add(self,D,E):
        if D==self.O: return E
        if E==self.O: return D
        a,b=D; c,d=E
        g,s,t=self.eg(a,c)
        if g==(1,): w=(); h=g
        else:
            h,k,w=self.eg(g,self.plus(b,d))
            s=self.mul(s,k); t=self.mul(t,k)
        u=self.exact(self.mul(a,c),self.mul(h,h))
        if u==(1,): return self.O
        v=self.plus(self.mul(self.mul(s,a),d),self.mul(self.mul(t,c),b))
        if w: v=self.plus(v,self.mul(w,self.plus(self.mul(b,d),self.f)))
        v=self.div(self.exact(v,h),u)[1]
        while len(u)>3:
            u=self.exact(self.plus(self.f,self.mul(v,v),-1),u)
            u=self.mul(u,(pow(u[-1],-1,self.p),))
            v=self.div(self.plus((),v,-1),u)[1]
        return u,v
    def times(self,n,D):
        out=self.O
        while n:
            if n&1: out=self.add(out,D)
            n//=2
            if n: D=self.add(D,D)
        return out
    def point(self,x,y):
        p=self.p
        if x.denominator%p==0: return self.O
        assert y.denominator%p
        z=x.numerator*pow(x.denominator,-1,p)%p
        w=y.numerator*pow(y.denominator,-1,p)%p
        assert (w*w-sum(a*pow(z,i,p) for i,a in enumerate(self.f)))%p==0
        return ((-z%p,1),(w,) if w else ())

primes=list(primerange(7,198))
@lru_cache(None)
def field(p):
    chi=np.zeros(p,dtype=np.int8)
    for i in range(1,p): chi[i]=1 if pow(i,(p-1)//2,p)==1 else -1
    a=np.arange(p,dtype=np.int64)
    b=a[1:(p+1)//2]
    nu=int(np.flatnonzero(chi==-1)[0])
    c1=[chi[(1+h*a)%p] for h in range(29)]
    c2=[chi[((1+h*a[:,None])**2-nu*(h*b[None,:])**2)%p] for h in range(29)]
    return c1,c2
def order(H,p):
    c1,c2=field(p)
    n1=p+1+int(np.prod([c1[h] for h in H[1:]],axis=0,dtype=np.int8).sum())
    # At b=0 in F_{p^2}, every nonzero F_p value is a square.
    n2=p*p+1+p-5+2*int(np.prod([c2[h] for h in H[1:]],axis=0,dtype=np.int8).sum())
    N=(n1*n1+n2)//2-p
    assert (n1*n1+n2)%2==0 and N%16==0
    return N
def root(H,x):
    a,b=x.numerator,x.denominator
    z=b*prod(b+a*h for h in H[1:])
    if z<0 or isqrt(z)**2!=z: return None
    return F(isqrt(z),b**3)
def known(H,x0):
    xs={F(0)}
    if x0 is not None: xs.add(x0)
    for b in range(1,76):
        for a in range(-75,76):
            if gcd(a,b)!=1: continue
            z=b*prod(b+a*h for h in H[1:])
            if z>0 and isqrt(z)**2==z: xs.add(F(a,b))
    pts=[(x,root(H,x)) for x in sorted(xs)]
    assert all(y is not None and y>0 for x,y in pts)
    return pts

def prove(H,x0):
    pts=known(H,x0)
    if len(pts)<2: return None
    # A primitive dependence modulo torsion would give a projective line
    # (a:b) mod ell surviving every reduction test. Rule out ell-torsion
    # globally by good reduction at a prime r != ell with ell not dividing #J.
    pairs=list(combinations(range(len(pts)),2))
    if x0 is not None:
        pairs.sort(key=lambda ij:{pts[i][0] for i in ij}!={F(0),x0})
    ells=(3,5,7,11)
    lines={(ij,l):set(range(l+1)) for ij in pairs for l in ells}
    traces=defaultdict(list); notors={}
    for p in primes:
        if len({h%p for h in H})!=6: continue
        N=order(H,p); J=Jac(H,p)
        Ds=[J.point(x,y) for x,y in pts]
        for ell in ells:
            if p==ell: continue
            if N%ell:
                notors.setdefault(ell,(p,N))
            else:
                h=N//8
                while h%ell==0: h//=ell
                levels=[]
                for D in Ds:
                    V=J.times(h,D); chain=[]
                    while V!=J.O:
                        chain.append(V); V=J.times(ell,V)
                        assert len(chain)<16
                    levels.append(chain)
                for ij in pairs:
                    L=lines[ij,ell]
                    if not L: continue
                    i,j=ij; t=max(len(levels[i]),len(levels[j]))
                    if not t: continue
                    A=levels[i][-1] if len(levels[i])==t else J.O
                    B=levels[j][-1] if len(levels[j])==t else J.O
                    # Indices k<ell denote (k:1); k=ell denotes (1:0).
                    keep={ell} if A==J.O else set()
                    V=B
                    for k in range(ell):
                        if V==J.O: keep.add(k)
                        V=J.add(V,A)
                    assert V==B
                    if L-keep:
                        L.intersection_update(keep)
                        traces[ij,ell].append((p,N,h*ell**(t-1),tuple(sorted(keep))))
            if ell in notors:
                for ij in pairs:
                    if not lines[ij,ell]:
                        return (H,tuple(pts[i][0] for i in ij),ell,notors[ell],traces[ij,ell])
    return None

result={k:prove(*v) for k,v in seeds.items()}
barrier={k for k in controls if result[k] is not None}
entire=[P for P,keys in cluster.items() if all(k in barrier for k in keys)]
print("Benchmark classes with certified rank >=2 / all:",len(barrier),len(controls))
print("Seven-subset rank barriers per benchmark cluster:",sorted(Counter(
      sum(k in barrier for k in keys) for keys in cluster.values()).items()))
print("Benchmark clusters inaccessible on every deletion:",len(entire),"/",len(cluster))
print("Rank lower bound not obtained for benchmark classes:",
      [seeds[k] for k in sorted(controls) if k not in barrier])
print("Certificates by auxiliary ell:",sorted(Counter(result[k][2] for k in barrier).items()))
print("24 high-coverage rank-screen failures: rank >=2 proven for",
      sum(result[model(H)] is not None for H in high))
print("High-coverage representatives still lacking a lower bound:",
      [H for H in high if result[model(H)] is None])
P=(0,1,2,5,7,12,15)
print("Rebuildable certificates for deletions of",P)
print("Format: chosen isomorphic H; rational x-pair on y^2=prod(1+h*x), positive y; ell;",
      "(r,#J(F_r)) excluding global ell-torsion; (p,#J(F_p), multiplier, surviving lines).")
for k in cluster[P]: print(result[k])
```
