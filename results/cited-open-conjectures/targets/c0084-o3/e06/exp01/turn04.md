```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from random import Random

E=(1,0,0,1,0,0)
S=((1,0,-3,-1,0,1),(-1,0,3,1,0,0),(1,1,0,-1,0,0))
roots=((1,0),(0,1),(1,1),(2,1),(3,1),(3,2))
def mul(g,h):
    a,b,c,d,p,q=g; A,B,C,D,P,Q=h
    return (a*A+b*C,a*B+b*D,c*A+d*C,c*B+d*D,a*P+b*Q+p,c*P+d*Q+q)
def tr(p,q): return (1,0,0,1,p,q)
@lru_cache(None)
def length(g):
    a,b,c,d,p,q=g; X=a+b+12*p; Y=c+d+12*q
    return sum(abs((i*X+j*Y)//12) for i,j in roots)
def reduced(g):
    word=[]
    while g!=E:
        for i,s in enumerate(S):
            h=mul(s,g)
            if length(h)<length(g):
                g=h; word.append(i); break
        else: raise AssertionError(g)
    return word
def interval(word):
    I={E}
    for i in word: I|={mul(g,S[i]) for g in I}
    return I
F=[E]
for f in F:
    for s in S[1:]:
        h=mul(f,s)
        if h not in F: F.append(h)
norms=sorted({(A*a+B*c,A*b+B*d) for A,B in ((2,1),(3,2)) for a,b,c,d,_,_ in F})
assert len(norms)==12
def bounds(D):
    return tuple(max(a*p+b*q for p,q in D) for a,b in norms)
def holes(D,H):
    lo=min(p for p,q in D); hi=max(p for p,q in D)
    L=min(q for p,q in D); U=max(q for p,q in D)
    return [(p,q) for p in range(lo,hi+1) for q in range(L,U+1)
            if (p,q) not in D and all(a*p+b*q<=h for (a,b),h in zip(norms,H))]
def chex(P):
    def cross(o,a,b): return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
    def half(seq):
        L=[]
        for p in seq:
            while len(L)>1 and cross(L[-2],L[-1],p)<=0: L.pop()
            L.append(p)
        return L[:-1]
    P=sorted(P)
    return half(P)+half(reversed(P))
rng=Random(72)
bad=Counter(); ns=Counter(); first={}; wh=Counter()
tests=[(a,b,f,h) for a,b in ((0,0),(1,0),(0,1),(1,1),(2,0),(0,2),(2,2))
       for f,h in product(F,F) if rng.random()<0.045]
tests += [(a,b,rng.choice(F),rng.choice(F))
          for a,b in ((4,1),(3,3),(1,5),(5,0),(0,6),(6,2)) for _ in range(3)]
for A,B,f,h in tests:
    w=mul(f,mul(tr(A,B),h)); I=interval(reduced(w))
    slices=defaultdict(set)
    for a,b,c,d,p,q in I: slices[(a,b,c,d)].add((p,q))
    for M,D in slices.items():
        H=bounds(D); missing=holes(D,H)
        ns[A,B]+=1
        if not missing: continue
        bad[A,B]+=1
        hull=chex(D)
        inside=[p for p in missing if len(hull)>=3 and
                all((v[0]-u[0])*(p[1]-u[1])>=(v[1]-u[1])*(p[0]-u[0])
                    for u,v in zip(hull,hull[1:]+hull[:1]))]
        wh[len(missing),len(inside)]+=1
        first.setdefault((A,B),(reduced(w),M,len(D),hull,missing[:8],inside[:8]))
print("tested tops",len(tests),"normal list",norms)
print("(dominant shift, slices, non-root-polygon slices):",
      [(key,ns[key],bad[key]) for key in sorted(ns)])
print("hole counts (normal hull,actual hull):",wh.most_common(24))
for key in [(1,1),(2,2),(3,3),(6,2),(5,0),(0,6)]:
    if key in first: print("example",key,first[key])

# Precisely identify the two unrestricted block-count sumsets.
# In axial coordinates of each hexagon its six generators have norm one.
steps={(1,0),(0,1),(1,-1),(-1,0),(0,-1),(-1,1)}
D={(0,0)}
for n in range(1,13):
    D={(a+c,b+d) for a,b in D for c,d in steps}
    poly={(a,b) for a,b in product(range(-n,n+1),repeat=2) if abs(a+b)<=n}
    assert poly-D==({(0,0)} if n==1 else set()) and not D-poly
print("orbit-sum hexagon check through n=12:",len(D))
```
