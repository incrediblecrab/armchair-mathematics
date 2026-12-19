```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial
from random import Random
import sympy as sp

# Try to close the OUTER directions of the original six-factor family.
# Remove marked zero walks, eliminate one length-two count by Vandermonde,
# and choose the elimination so its remaining factorial ratio is log-concave.
seed=((0,3),(3,6),(0,6),(0,2),(3,5),(6,8))
factors=((2,5),(5,8),(2,8),(2,4),(5,7),(1,8))
def cross(e,f):
    a,b=e;c,d=f
    return a<c<b<d or c<a<d<b
S=sp.symbols("a0 a1 a2 x0 x1 x2")
@lru_cache(None)
def pto(e):
    i,j=e
    if j-i in (1,8):return sp.Integer(1)
    if e in seed:return S[seed.index(e)]
    k,l=next(f for f in seed if cross(e,f))
    def P(a,b):return pto(tuple(sorted((a,b))))
    return sp.cancel((P(i,k)*P(j,l)+P(i,l)*P(j,k))/P(k,l))

rad=48; unit=[rad**i for i in range(6)]
@lru_cache(None)
def terms(e):
    n,d=sp.fraction(pto(e))
    assert d==sp.prod(v for v,f in zip(S,seed) if cross(e,f))
    return [(sum(a*b for a,b in zip(u,unit)),int(c)) for u,c in sp.Poly(n,*S).terms()]
def direct(p):
    assert 2*sum(p)+2<rad
    out={0:1}
    for e,n in zip(factors,p):
        for _ in range(n):
            new=defaultdict(int)
            for u,c in out.items():
                for v,w in terms(e):new[u+v]+=c*w
            out=new
    return out

@lru_cache(None)
def C(n,k):return comb(n,k) if 0<=k<=n else 0
@lru_cache(None)
def fac(n):return factorial(n)

# q=h1 is free. k_i marks group i zeros and contributes to central A_{i+1}.
# Thus R0 is constant, R1=C0+q, R2=F0-q. For eliminated t_i set
# l=i+1, r=i-1, u=t_l, v=t_r, w=h_r-u-v, D_i=R_r+h_l-h_r.
def reduced(p,A,h):
    N=[p[i]+p[i+3] for i in range(3)]
    E=[N[i]+h[i-1]-h[(i+1)%3] for i in range(3)]
    k=[A[(i+1)%3]-E[(i+1)%3] for i in range(3)]
    return [n-v for n,v in zip(N,k)],k
def differences(R,h):
    return tuple(R[i-1]+h[(i+1)%3]-h[i-1] for i in range(3))
def kernel(p,A,h,i,u,v):
    R,k=reduced(p,A,h); l=(i+1)%3;r=(i-1)%3
    if any(not 0<=k[g]<=p[g+3] for g in range(3)) or min(h)<0:return 0
    w=h[r]-u-v; D=R[r]+h[l]-h[r]
    den=(u,h[l]-u,R[i]-h[l]+u,R[r]-h[i]+h[l]-u,
         v,R[r]-v,R[l]-h[r]+v,h[i]-v)
    if min(*den,w,w+D)<0:return 0
    num=fac(w+D);bot=fac(w)
    for t in den:bot*=fac(t)
    for g in range(3):num*=C(p[g+3],k[g])*fac(R[g])
    assert num%bot==0
    return num//bot

# Explicit unimodular coordinates giving ONLY differences among 0,q,s,t.
# Index 2: s=u,t=q-v; index 1: s=-u,t=v; index 0: s=u,t=-v.
# Check every affine factorial argument symbolically (including the offset
# D), not just on rows for which a particular elimination happens to work.
q,s,t,c,f,b,g,r0=sp.symbols('q s t C F h0 h2 R0')
R=(r0,c+q,f-q);h=(b,q,g)
allowed={(0,0,0)}
basis=[(0,0,0),(1,0,0),(0,1,0),(0,0,1)]
allowed|={tuple(a-b for a,b in zip(x,y)) for x in basis for y in basis}
for i,(u,v) in enumerate(((s,-t),(-s,t),(s,q-t))):
    l=(i+1)%3;r=(i-1)%3
    D=R[r]+h[l]-h[r];w=h[r]-u-v
    args=(u,h[l]-u,R[i]-h[l]+u,R[r]-h[i]+h[l]-u,
          v,R[r]-v,R[l]-h[r]+v,h[i]-v,w)
    assert all(sp.diff(D,z)==0 for z in (q,s,t))
    assert all(tuple(sp.diff(y,z) for z in (q,s,t)) in allowed for y in args)
    print("Eliminating t",i,": constant D =",sp.expand(D),"; 9 difference arguments verified.")
assert sp.expand(sum(differences(R,h))-sum(R))==0

rng=Random(131319);stats=Counter();signs=Counter();mid=Counter()
for p in [(2,1,1,3,2,2),(0,2,1,5,3,2),(3,2,2,3,3,3),(0,0,0,3,4,5)]:
    P=direct(p)
    for shift in range(3):
        idx=[(shift+i)%3 for i in range(3)]
        pp=tuple(p[i] for i in idx)+tuple(p[i+3] for i in idx)
        xj=3+idx[1]; uu=unit[xj]
        roots=sorted({n-(n//uu%rad)*uu for n in P})
        for root in rng.sample(roots,min(650,len(roots))):
            a=tuple(root//v%rad for v in unit)
            A=tuple(a[i] for i in idx); H=[a[3+i] for i in idx]
            N=[pp[i]+pp[3+i] for i in range(3)]
            R,k=reduced(pp,A,H); D=differences(R,H)
            assert sum(D)==sum(R) and max(D)>=0
            signs[tuple(i for i,v in enumerate(D) if v>=0)]+=1
            j=max(range(3),key=lambda i:D[i])
            points={}
            for Q in range(N[0]+N[1]+1):
                H[1]=Q;R,k=reduced(pp,A,H)
                assert differences(R,H)==D
                expected=P.get(root+Q*uu,0)
                if any(not 0<=k[i]<=pp[3+i] for i in range(3)):
                    assert expected==0;continue
                for i in range(3):
                    l=(i+1)%3;r=(i-1)%3
                    total=0
                    for u in range(R[l]+1):
                        for v in range(R[r]+1):
                            wt=kernel(pp,A,H,i,u,v)
                            total+=wt
                            if i==j and wt:
                                ss,tt=((u,-v),(-u,v),(u,Q-v))[i]
                                points[Q,ss,tt]=wt
                    assert total==expected,(pp,A,H,i,total,expected)
                    stats["Vandermonde coefficients matched"]+=1
            assert points
            keys=list(points)
            for _ in range(min(25,len(keys)**2)):
                x,y=rng.choice(keys),rng.choice(keys)
                lo=tuple((a+b)//2 for a,b in zip(x,y))
                hi=tuple((a+b+1)//2 for a,b in zip(x,y))
                assert points.get(lo,0)*points.get(hi,0)>=points[x]*points[y],(pp,A,H,j,x,y)
                mid[j]+=1
            stats["whole outer rows matched all three ways"]+=1
print("Exact independent Ptolemy comparisons:",dict(stats))
print("Nonnegative D-index patterns:",dict(signs))
print("Discrete midpoint inequalities on the UNSUMMED kernel, by elimination:",dict(mid))
```
