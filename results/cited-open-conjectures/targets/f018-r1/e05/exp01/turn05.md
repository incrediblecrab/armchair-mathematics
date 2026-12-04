```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import comb, factorial
from random import Random

def edge(u,v): return tuple(sorted((u%9,v%9)))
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
def canon(s):
    return min(tuple(sorted(edge(a+3*k,b+3*k) for a,b in s)) for k in range(3))
def C(n,k):return comb(n,k) if 0<=k<=n else 0
def structure(s,p):
    r=[0]*3; M=[0]*3; V=[0]*3; W=[0]*3
    for e,n in zip(s,p):
        if e in wings: W[wings.index(e)]+=n;continue
        i,l,f=walk[e];r[i]+=n;M[i]+=(1-l)*n;V[(i+1)%3]+=f*n
    K=[]
    for i in range(3):
        if M[i]==0 and V[i]==r[i-1]: K.append('F')
        elif M[i]==r[i]: K.append('R' if V[i] else 'N')
        else:
            assert V[i]==r[i-1]
            K.append('L')
    # Random subsamples interfere only if the same group has BOTH a
    # nontrivial left-ineligible subset and a nontrivial right-eligible subset.
    collision=any(0<M[i]<r[i] and 0<V[(i+1)%3]<r[i] for i in range(3))
    return r,M,V,W,K,collision
coverage=Counter()
for s in subs:
    r,m,v,w,K,col=structure(s,[1]*len(s))
    for j in range(3):
        old=K[j] in 'FN' or all(K[i]!='L' for i in range(3) if i!=j)
        coverage[old,not col]+=1
print("Central support/direction counts by (previous Ferrers/constant certificate, separable endpoint tables):",dict(coverage))

def lc(seq):
    nz=[i for i,z in enumerate(seq) if z]
    return (not nz or nz[-1]-nz[0]+1==len(nz)) and all(
        y*y>=x*z for x,y,z in zip(seq,seq[1:],seq[2:]))

@lru_cache(None)
def hyper(N,m,t,b,k):
    if t<0 or t>N:return Q(0)
    return Q(sum(C(m,u)*C(N-m,t-u)*C(b+u,k)
                 for u in range(max(0,t-N+m),min(m,t)+1)),C(N,t))
def open_kernel(s,p,h,A,j,stats):
    r,M,V,w,K,col=structure(s,p)
    assert not col and K[j] in 'LR'
    d=[r[i-1]-h[i] for i in range(3)]
    E=[r[i]+h[i-1]-h[(i+1)%3] for i in range(3)]
    k=[a-e for a,e in zip(A,E)]
    # Orient so the free opportunity is b + the number in a distinguished
    # subset of group 0 that choose its t-category. Reverse exchanges t,z.
    rev=K[j]=='R'
    ids=[(j-1-i if rev else j+i)%3 for i in range(3)]
    vertex=[(x+int(rev))%3 for x in ids]
    R=[r[x] for x in ids]
    d0,d1,d2=[-d[v] if rev else d[v] for v in vertex]
    m=V[j] if rev else M[j]
    b=w[j]+(0 if rev else r[j]+d[j]-m)
    def weight(i,t):
        v=vertex[i]; T=t-d[v] if rev else t; Z=T+d[v]
        if K[v]=='N': return Q(C(w[v],k[v]))
        if K[v]=='F': return Q(C(w[v]+r[v]+d[v],k[v]))
        if K[v]=='L':return hyper(r[v],M[v],T,w[v]+r[v]+d[v]-M[v],k[v])
        return hyper(r[v-1],V[v],Z,w[v],k[v])
    us=range(max(0,-d1),R[1]+1); vs=range(max(0,-d2),R[2]+1)
    def recip(n):return Q(1,factorial(n)) if n>=0 else Q(0)
    f={u:weight(1,u)*recip(u) for u in us}
    g={v:weight(2,v)*recip(v)*recip(d2+v) for v in vs}
    assert lc(list(f.values())) and lc(list(g.values()))
    # Matrix of the path opened at group 0: a reversed binomial-transform
    # kernel, then two reversed factorial-convolution kernels.
    ab=[[sum(C(R[0]-i,d1+u)*f[u]*recip(R[1]-d2-u-v) for u in us)*g[v]
         for v in vs] for i in range(R[0]+1)]
    H=[[sum(av*recip(R[2]-d0-v-q) for av,v in zip(row,vs))
        for q in range(R[0]+1)] for row in ab]
    assert all(lc(row) for row in H) and all(lc(col) for col in zip(*H))
    for i in range(R[0]):
        for q in range(R[0]):
            assert H[i][q]*H[i+1][q+1]<=H[i+1][q]*H[i][q+1]
    diag=[row[t]*recip(d0+t) for t,row in enumerate(H)]
    assert lc(diag)
    hist=defaultdict(Q)
    for u in range(m+1):
        z=C(m,u)*factorial(R[1])*factorial(R[2])*sum(
            C(R[0]-m,t-u)*wgt for t,wgt in enumerate(diag))
        if z:
            assert b+u>=0 and z.denominator==1
            hist[b+u]=int(z)
    assert lc([hist.get(i,0) for i in range(max(hist,default=-1)+1)])
    ans=[sum(c*C(i,q) for i,c in hist.items()) for q in range(max(hist,default=-1)+1)]
    assert lc(ans)
    stats['open matrices']+=1;stats['local reverse-TP2 minors']+=R[0]**2
    stats['row triples']+=max(0,len(ans)-2)
    return E[j],ans

# Independent Ptolemy numerator convolution, for all base coefficients used
# in the checks. Each packed digit has enough room for twice the degree.
import sympy as sp
S=sp.symbols('a0 a1 a2 x0 x1 x2')
@lru_cache(None)
def pto(e):
    i,j=e
    if j-i in (1,8):return sp.Integer(1)
    if e in seed:return S[seed.index(e)]
    k,l=next(f for f in seed if cross(e,f))
    return sp.cancel((pto(edge(i,k))*pto(edge(j,l))+pto(edge(i,l))*pto(edge(j,k)))/pto((k,l)))
B=64;U=[B**i for i in range(6)]
def unpack(u):return tuple(u//d%B for d in U)
def mult(s,p):
    assert 2*sum(p)+2<B
    P={0:1}
    for e,m in zip(s,p):
        n,d=sp.fraction(pto(e))
        assert d==sp.prod(t for t,f in zip(S,seed) if cross(e,f))
        f=[(sum(a*b for a,b in zip(u,U)),int(c)) for u,c in sp.Poly(n,*S).terms()]
        for _ in range(m):
            T=defaultdict(int)
            for u,c in P.items():
                for v,b in f:T[u+v]+=b*c
            P=T
    return P
rng=Random(51323); stats=Counter()
# Include non-maximal separable supports that are not subsets of a separable
# six-factor representative modulo rotation.
separable=[s for s in subs if not structure(s,[1]*len(s))[-1]]
sets={frozenset(s) for s in separable}
maximal=[s for s in separable if canon(s)==s and
         not any(frozenset(s)|{e} in sets for e in set(D)-set(s))]
for s in maximal:
    p=tuple(1+(2*i+1)%3 for i in range(len(s)))
    if sum(p)<9:p=(p[0]+9-sum(p),*p[1:])
    K=structure(s,p)[4]
    if all(t in 'FN' for t in K):continue
    P=mult(s,p);keys=list(P)
    for j,kj in enumerate(K):
        if kj in 'FN':continue
        seen=set()
        for u in rng.sample(keys,min(120,len(keys))):
            a=unpack(u);A=a[:3];h=a[3:]; base=u-A[j]*U[j]
            if base in seen:continue
            seen.add(base)
            start,row=open_kernel(s,p,h,A,j,stats)
            expect=[P.get(base+v*U[j],0) for v in range(2*sum(p)+1)]
            actual=[0]*len(expect)
            actual[start:start+len(row)]=row
            assert actual==expect,(s,p,j,A,h,start,row,expect)
            stats['reversed' if kj=='R' else 'forward']+=1
    stats['products']+=1
print("Separable maximal supports up to rotation:",len(maximal))
print("Opened-path formula checked against complete Ptolemy rows:",dict(stats))
```
