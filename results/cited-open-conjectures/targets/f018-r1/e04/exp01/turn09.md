```python
from collections import Counter, defaultdict
from functools import cache, reduce
from itertools import combinations, combinations_with_replacement
from math import comb
from operator import xor
from fractions import Fraction
import sympy as sp

# For every minimal deficient A4 realization, add t copies of any compatible
# diagonal, with the same ideal on the two sides. Certify the resulting
# Laurent minor for all integer t >= 0, not just for the sampled t.
T=((0,2),(0,3),(0,5),(3,5))
n=4
B=sp.Matrix([[0,-1,0,0],[1,0,-1,1],[0,1,0,-1],[0,-1,1,0]])
I=B.inv()
V=[tuple(map(int,I[:,j])) for j in range(n)]
def cross(x,y):
    a,b=x;c,d=y
    return a<c<b<d or c<a<d<b
bd={(0,6)}|{(i,i+1) for i in range(6)}
X=sorted(set(combinations(range(7),2))-bd-set(T))
def bits(m): return tuple(m>>i&1 for i in range(n))
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def pack(a): return sum(x*32**i for i,x in enumerate(a))
E={x:{bits(1<<j):1} for j,x in enumerate(T)}
E.update({x:{(0,)*n:1} for x in bd})
def ex(x):
    if x not in E:
        a,c=x;j,(b,d)=next((j,y) for j,y in enumerate(T) if cross(x,y))
        q=lambda i,k:tuple(sorted((i,k)))
        D=Counter()
        for u,v in [(q(a,b),q(c,d)),(q(a,d),q(b,c))]:
            for f,s in ex(u).items():
                for g,t in ex(v).items():
                    D[tuple(f[i]+g[i]-(i==j) for i in range(n))]+=s*t
        E[x]=D
    return E[x]
masks=[];gs=[];path=[]
for x in X:
    P=ex(x)
    assert set(P.values())=={1}
    heights=[tuple(map(int,I*sp.Matrix(k))) for k in P]
    low=tuple(map(min,zip(*heights)))
    gs.append(tuple(map(int,B*sp.Matrix(low))))
    S=set()
    for h in heights:
        d=tuple(a-b for a,b in zip(h,low))
        assert set(d)<={0,1}
        S.add(sum(z<<i for i,z in enumerate(d)))
    p=sum(1<<i for i,y in enumerate(T) if cross(x,y))
    assert 0 in S and p in S
    path.append(p);masks.append(S)

# Every connected subpath of a target is a candidate segment; extract its
# actual endpoint contexts directly from that target's Ptolemy expansion.
seg=[]
for m in range(1,1<<n):
    if not any(m&p==m for p in path): continue
    seen=m&-m
    while True:
        t=seen
        for i in range(n):
            if seen>>i&1:
                t|=sum(1<<j for j in range(n) if m>>j&1 and B[i,j])
        if seen==t:break
        seen=t
    if seen==m:seg.append(m)
opt={}
for m in seg:
    for s in (1,-1):
        opt[s*m]=[(i,a) for i,S in enumerate(masks) for a in S
                  if a&m==(0 if s==1 else m) and (a^m) in S]
def compatible(i,xs):return all(not cross(X[i],X[q]) for q in xs)
wt={m:pack(bits(m)) for m in seg}
rows=defaultdict(set);nsol=0
for k in range(3,8):
    for L in combinations_with_replacement(seg,k):
        if reduce(xor,L):continue
        half=sum(wt[m] for m in L)//2
        D={0:(1,0)}
        for t,m in enumerate(L):
            new=D.copy()
            for a,(count,sel) in D.items():
                dest=a+wt[m]
                new[dest]=(min(2,count+new.get(dest,(0,0))[0]),sel|1<<t)
            D=new
        if half in D:continue
        for j,v in enumerate(V):
            count,sel=D.get(half+pack(v),(0,0))
            if count!=1:continue
            sg=tuple(m if sel>>i&1 else -m for i,m in enumerate(L))
            cur={((),(0,)*n)}
            for e in sorted(sg,key=lambda e:len(opt[e])):
                cur={(tuple(sorted(xs+(i,))),add(h,bits(a)))
                     for xs,h in cur for i,a in opt[e] if compatible(i,xs)}
            if cur:nsol+=1
            for xs,h in cur:rows[xs].add((j,add(h,v)))
assert nsol==28 and sum(map(len,rows.values()))==190

def trim(a):
    while a and not a[-1]:a.pop()
    return tuple(a)
def ev(a,t):
    return sum(c*comb(t,k) for k,c in enumerate(a) if k<=t and c)
def diffs(a):
    out=[]
    while a:
        out.append(a[0])
        a=[y-x for x,y in zip(a,a[1:])]
    return trim(out)
def minor(A,t):
    l,m,r=(ev(a,t) for a in A)
    return m*m-l*r
def certify(A):
    deg=max(2*(len(A[1])-1),len(A[0])+len(A[2])-2)
    d=list(diffs([minor(A,t) for t in range(deg+1)]))
    if not d:return "zero",0
    if d[-1]<0:
        t=1
        while minor(A,t)>=0:t*=2
        return "failure",t
    for t in range(501):
        if d[0]<0:return "failure",t
        if min(d)>=0:return "positive",t
        d=[x+y for x,y in zip(d,d[1:]+[0])]
    # Fallback: isolate all real roots exactly. Sign at integers can only
    # change across a root; test adjacent integers and the initial endpoint.
    z=sp.Symbol("z")
    f=sp.Poly(sum(sp.Rational(c,sp.factorial(k))*sp.prod(z-i for i in range(k))
                  for k,c in enumerate(d) if c),z)
    points={0}
    for (lo,hi),mult in f.intervals(eps=sp.Rational(1,4)):
        points.update(t for t in range(int(sp.floor(lo))-1,int(sp.ceiling(hi))+2) if t>=0)
    for t in sorted(points):
        if f.eval(t)<0:return "failure",501+t
    return "root-certified",501

stats=Counter();byj=Counter();maxshift=0;maxdeg=0;mind={};firstbad=None
for xs,J in sorted(rows.items()):
    pol={(0,)*n:1}
    for q in xs:
        out=Counter()
        for m in masks[q]:
            a=bits(m)
            for h,c in pol.items():out[add(h,a)]+=c
        pol=out
    U=tuple(sum(path[q]>>i&1 for q in xs) for i in range(n))
    shift=tuple(sum(gs[q][i] for q in xs) for i in range(n))
    for q in range(len(X)):
        if not compatible(q,xs):continue
        for b in sorted(masks[q]):
            # Complement precisely the coordinates occupied by the padding
            # ideal b. After stripping its monomial, the padding factor is
            # 1+Q with all Q exponents nonnegative and nonzero.
            steps=tuple(bits(m^b) for m in masks[q] if m!=b)
            def refl(h):return tuple(U[i]-a if b>>i&1 else a for i,a in enumerate(h))
            @cache
            def coefficients(z):
                a=[pol.get(refl(z),0)]
                for step in steps:
                    prev=tuple(x-y for x,y in zip(z,step))
                    if min(prev)<0:continue
                    f=coefficients(prev)
                    if len(a)<=len(f):a.extend([0]*(len(f)+1-len(a)))
                    for k,c in enumerate(f):a[k+1]+=c
                return trim(a)
            for j,h in sorted(J):
                A=tuple(coefficients(refl(tuple(y+e*w for y,w in zip(h,V[j]))))
                        for e in (-1,0,1))
                assert all(a and a[0]>0 for a in A)
                typ,t=certify(A);stats[typ]+=1;byj[j]+=1
                maxshift=max(maxshift,t);maxdeg=max(maxdeg,max(map(len,A))-1)
                if typ=="failure" and firstbad is None:
                    center=tuple(map(int,sp.Matrix(shift)+B*sp.Matrix(h)
                                     +t*(sp.Matrix(gs[q])+B*sp.Matrix(bits(b)))))
                    firstbad=(T,T[j],tuple(X[i] for i in xs),X[q],b,t,center,
                              tuple(ev(a,t) for a in A))
                for u in (1,16,256):
                    l,m,r=(ev(a,u) for a in A)
                    if u not in mind or m*m*mind[u][1]<mind[u][0]*l*r:
                        mind[u]=(m*m,l*r,j,xs,h,q,b,(l,m,r))
            coefficients.cache_clear()
print("A4 all 28 minimal nonsplits, 190 distinct original rows")
print("one-factor padding families by direction",sorted(byj.items()),
      "all-integer certificates",dict(stats),"max certificate shift",maxshift,
      "max single coefficient degree",maxdeg)
for u,(num,den,j,xs,h,q,b,tr) in sorted(mind.items()):
    cen=tuple(map(int,sum((sp.Matrix(gs[i]) for i in xs),sp.zeros(n,1))+B*sp.Matrix(h)
                  +u*(sp.Matrix(gs[q])+B*sp.Matrix(bits(b)))))
    print("sample t",u,"minimum",Fraction(num,den),"direction",T[j],
          "original factors",[X[i] for i in xs],"padded arc",X[q],"ideal mask",b,
          "Laurent center",cen,"triple",tr)
print("counterexample",firstbad)
```
