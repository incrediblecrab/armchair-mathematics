```python
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import gcd
from collections import Counter

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])

def prim(a):
    g=gcd(*a)
    return tuple(x//g for x in a) if g else tuple(a)

def hull2(pts):
    pts=sorted(set(pts))
    def half(ps):
        h=[]
        for p in ps:
            while len(h)>=2:
                a,b=h[-2:]
                if (b[0]-a[0])*(p[1]-a[1])>(b[1]-a[1])*(p[0]-a[0]):
                    break
                h.pop()
            h.append(p)
        return h[:-1]
    return half(pts)+half(pts[::-1])

S=(1,1,-1,-1)
I=[tuple(int(i==j) for i in range(4)) for j in range(4)]
def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))

def cell(H):
    # h.lambda >= 0, x=(lambda1,lambda2,lambda3).
    H=list(dict.fromkeys(prim(h) for h in H))
    if any(max(h)<=0 and min(h)<0 for h in H):
        return []
    H=[h for h in H if max(h)!=min(h)]
    N=[tuple(a-h[0] for a in h[1:]) for h in H]
    verts=set()
    for i,j,k in combinations(range(len(H)),3):
        c=cross(N[j],N[k])
        det=dot(N[i],c)
        if not det:
            continue
        d=cross(N[k],N[i])
        e=cross(N[i],N[j])
        v=tuple(-H[i][0]*p-H[j][0]*q-H[k][0]*r for p,q,r in zip(c,d,e))
        if all((dot(n,v)+h[0]*det)*det>=0 for n,h in zip(N,H)):
            verts.add(tuple(F(t,det) for t in v))
    if not verts or any(all(dot(n,v)==-h[0] for v in verts) for n,h in zip(N,H)):
        return []
    facets=[]
    for n,h in zip(N,H):
        k=max(range(3),key=lambda j:abs(n[j]))
        p=hull2(tuple(v[j] for j in range(3) if j!=k) for v in verts if dot(n,v)==-h[0])
        twice=sum(a[0]*b[1]-a[1]*b[0] for a,b in zip(p,p[1:]+p[:1]))
        if twice:
            facets.append((n,abs(twice/n[k])))
    dirs=set()
    for (n,_),(m,_) in combinations(facets,2):
        v=prim(cross(n,m))
        if any(v):
            dirs.add(max(v,tuple(-a for a in v)))
    out=[]
    for v in dirs:
        d=(-sum(v),)+v
        tv=sum(max(0,a) for a in d)
        # 2*brightness(v) = area / (3V) before dividing by the transformed length.
        w=sum(f*max(0,dot(n,v)) for n,f in facets)
        out.append((w/tv,d,w))
    return sorted(out)

def cells(L,den):
    scores=[tuple(den*x for x in S),tuple(-den*x for x in S),L]
    return [cell(I+[sub(a,b) for b in scores if a!=b]) for a in scores]

pairs=list(combinations_with_replacement(range(-3,4),2))
stats=Counter()
near=[]
for den in range(1,5):
    for p,q in combinations_with_replacement(pairs,2):
        L=p+q
        if gcd(den,*L)!=1 or max(L)<=0 or L in [tuple(den*x for x in S),tuple(-den*x for x in S)]:
            continue
        C=cells(L,den)
        if not all(C):
            stats[den,"not three cells"]+=1
            continue
        lb=sum(c[0][0] for c in C)
        rel="below" if 2*lb<1 else "above" if 2*lb>1 else "equal"
        stats[den,rel]+=1
        near.append((lb,den,L,tuple(c[0][:2] for c in C)))
print("Independent exact affine lower bound (diameter <= 1):",sorted(stats.items()))
print("Smallest cases:")
for r in sorted(near)[:12]:
    print(r)
print("Calibration L=0:",[c[0] if c else None for c in cells((0,0,0,0),1)])
```
