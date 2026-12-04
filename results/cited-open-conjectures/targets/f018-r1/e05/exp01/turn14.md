```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb, factorial
from random import Random
import sympy as sp

# Extend the three-walk Vandermonde certificate to outer rows with a mix of
# right-only, full and absent opportunities. Full marks cost a scalar, not
# a walk deletion, so the two neighboring reduced group sizes need not vary.
def edge(i,j): return tuple(sorted((i%9,j%9)))
def cross(e,f):
    a,b=e;c,d=f
    return a<c<b<d or c<a<d<b
seed=((0,3),(3,6),(0,6),(0,2),(3,5),(6,8))
wings=[edge(3*i+1,3*i+3) for i in range(3)]
walk={edge(3*i+2-l,3*i+5-r):(i,l,r)
      for i in range(3) for l in (0,1) for r in (0,1)}
D=sorted(set(walk)|set(wings))
subs=[s for n in range(3,7) for s in combinations(D,n)
      if not any(cross(e,f) for e,f in combinations(s,2))
      and {walk[e][0] for e in s if e in walk}=={0,1,2}]
def rotate(s,k):return tuple(sorted(edge(a+3*k,b+3*k) for a,b in s))
def cfg(s,p,j):
    sh=(j-1)%3
    N=[0]*3; L=[0]*3; B=[0]*3; W=[0]*3
    for e,m in zip(s,p):
        if e in wings:W[(wings.index(e)-sh)%3]+=m
        else:
            i,l,r=walk[e];i=(i-sh)%3
            N[i]+=m;L[i]+=l*m;B[i]+=r*m
    K=['F' if L[i]==N[i] and B[i-1]==N[i-1] else
       'L' if L[i] else 'R' if B[i-1] else 'N' for i in range(3)]
    assert all(not W[i] or K[i]=='F' for i in range(3))
    return N,B,W,K
def method(K):
    if 'L' in K:return 'outside FNR'
    if 'N' in (K[0],K[2]):return 'at most one coefficient'
    if 'R' in (K[0],K[2]):return 'all layers by Vandermonde'
    return 'two full neighbors, test D1'
print("All-turn outer support/directions:",dict(Counter(
    method(cfg(s,(1,)*len(s),j)[3]) for s in subs for j in range(3))))

@lru_cache(None)
def C(n,k):return comb(n,k) if 0<=k<=n else 0
@lru_cache(None)
def fac(n):return factorial(n)
def reduce(cfg,A,h):
    N,B,W,K=cfg
    k=[A[i]-N[i]-h[i-1]+h[(i+1)%3] for i in range(3)]
    R=N[:]; c=1
    for i in range(3):
        g=(i-1)%3
        if K[i]=='R':
            c*=C(B[g],k[i]);R[g]-=k[i]
        else:
            c*=C(W[i]+(N[i]+N[g]-h[i] if K[i]=='F' else 0),k[i])
    return R,c
def delta(R,h):
    return [R[i-1]+h[(i+1)%3]-h[i-1] for i in range(3)]

def value(R,h,i,u,v,D):
    l=(i+1)%3;r=(i-1)%3;w=h[r]-u-v
    den=(u,h[l]-u,R[i]-h[l]+u,R[r]-h[i]+h[l]-u,
         v,R[r]-v,R[l]-h[r]+v,h[i]-v,w)
    if min(*den,w+D)<0:return 0
    b=1
    for e in den:b*=fac(e)
    a=fac(w+D)*fac(R[0])*fac(R[1])*fac(R[2])
    assert a%b==0
    return a//b

q,s,t,r0,c,f,h0,h2=sp.symbols('q s t R0 C F h0 h2')
h=(h0,q,h2)
basis=[(0,0,0),(1,0,0),(0,1,0),(0,0,1)]
allowed={tuple(a-b for a,b in zip(x,y)) for x in basis for y in basis}
for alpha in (0,1):
    for beta in (0,1):
        R=(r0,c+alpha*q,f-beta*q)
        for i,(u,v) in enumerate(((s,-t),(-s,t),(s,q-t))):
            if (i==0 and not beta) or (i==2 and not alpha):continue
            l=(i+1)%3; r=(i+2)%3
            assert not sp.diff(delta(R,h)[i],q)
            factors=(u,h[l]-u,R[i]-h[l]+u,R[r]-h[i]+h[l]-u,
                     v,R[r]-v,R[l]-h[r]+v,h[i]-v,h[r]-u-v)
            assert all(tuple(sp.diff(e,z) for z in (q,s,t)) in allowed for e in factors)
print("All constant-D eliminations for the four reduced-size slope pairs use only coordinate differences.")

X=sp.symbols('a0 a1 a2 x0 x1 x2')
@lru_cache(None)
def pto(e):
    i,j=e
    if j-i in (1,8):return sp.Integer(1)
    if e in seed:return X[seed.index(e)]
    k,l=next(f for f in seed if cross(e,f))
    def P(a,b):return pto(edge(a,b))
    return sp.cancel((P(i,k)*P(j,l)+P(i,l)*P(j,k))/P(k,l))
rad=48;unit=[rad**i for i in range(6)]
@lru_cache(None)
def terms(e):
    n,d=sp.fraction(pto(e))
    assert d==sp.prod(v for v,f in zip(X,seed) if cross(e,f))
    return [(sum(x*y for x,y in zip(u,unit)),int(c)) for u,c in sp.Poly(n,*X).terms()]
def direct(s,p):
    assert 2*sum(p)+2<rad
    M={0:1}
    for e,m in zip(s,p):
        for _ in range(m):
            P=defaultdict(int)
            for x,y in M.items():
                for v,c in terms(e):P[x+v]+=y*c
            M=P
    return M

rng=Random(140475); stats=Counter(); gap=None
for sup in subs:
    if min(rotate(sup,k) for k in range(3))!=sup:continue
    if 'L' in cfg(sup,(1,)*len(sup),1)[3]:continue
    p=tuple(1+(2*i+1)%3 for i in range(len(sup)))
    if sum(p)<9:p=(p[0]+9-sum(p),*p[1:])
    P=direct(sup,p)
    for j in range(3):
        conf=cfg(sup,p,j);N,B,W,K=conf;sh=(j-1)%3
        uj=unit[j+3];roots=sorted({u-u//uj%rad*uj for u in P})
        for root in rng.sample(roots,min(100,len(roots))):
            a=tuple(root//w%rad for w in unit)
            A=tuple(a[(i+sh)%3] for i in range(3))
            H=[a[3+(i+sh)%3] for i in range(3)]
            whole=[P.get(root+i*uj,0) for i in range(N[0]+N[1]+1)]
            if method(K)=='at most one coefficient':
                assert sum(bool(x) for x in whole)==1
                stats['singleton rows independently confirmed']+=1
                continue
            H[1]=next(i for i,c in enumerate(whole) if c)
            R,m=reduce(conf,A,H);ds=delta(R,H)
            eligible=[i for i in (0,1,2) if i==1 or (i==0 and K[0]=='R') or (i==2 and K[2]=='R')]
            # For feasible walks, h0<=R2+R0 and h1<=R0+R1.
            # Hence D1<0 implies BOTH D0 and D2 are positive.
            assert ds[1]>=0 or min(ds[0],ds[2])>0
            good=[i for i in eligible if ds[i]>=0]
            if not good:
                assert K[0]==K[2]=='F'
                stats['two full neighbors, D1 negative']+=1
                if gap is None and sum(bool(x) for x in whole)>=3:
                    gap=(sup,p,j,A,tuple(H),ds,whole)
                continue
            i=max(good,key=lambda i:ds[i]);d=ds[i];points={};scalar=[]
            for Q,expected in enumerate(whole):
                H[1]=Q;R,m=reduce(conf,A,H)
                assert delta(R,H)[i]==d
                if not m:
                    assert not expected;scalar.append(0);continue
                scalar.append(m*fac(R[0])*fac(R[1])*fac(R[2]))
                tot=0
                for u in range(R[(i+1)%3]+1):
                    for v in range(R[i-1]+1):
                        z=m*value(R,H,i,u,v,d);tot+=z
                        if z:
                            ss,tt=((u,-v),(-u,v),(u,Q-v))[i]
                            points[Q,ss,tt]=z
                assert tot==expected,(sup,p,j,A,H,i,tot,expected)
            assert all(y*y>=x*z for x,y,z in zip(scalar,scalar[1:],scalar[2:]))
            pts=list(points)
            for _ in range(min(12,len(pts)**2)):
                x,y=rng.choice(pts),rng.choice(pts)
                lo=tuple((a+b)//2 for a,b in zip(x,y))
                hi=tuple((a+b+1)//2 for a,b in zip(x,y))
                assert points.get(lo,0)*points.get(hi,0)>=points[x]*points[y]
                stats['unsummed midpoint checks']+=1
            stats['whole scalar-times-kernel Ptolemy matches']+=1
            stats['positive-endpoint triples matched']+=sum(bool(l*r) for l,r in zip(whole,whole[2:]))
print("Exact mixed-mark outer tests:",dict(stats))
print("First nontrivial row outside this sufficient certificate (not a violation):",gap)
```
