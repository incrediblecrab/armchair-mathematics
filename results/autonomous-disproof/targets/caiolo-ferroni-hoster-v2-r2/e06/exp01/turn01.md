```python
from itertools import product, combinations
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import comb, prod
import random

n = 9
cells = [(a,b) for a in range(2,n-1) for b in range(a+1,n)]
def nested(a,b):
    cap = (a,b-a,n-b)
    types = list(product(*(range(k+1) for k in cap)))
    def rk(s):
        return min(sum(s), 2+s[1]+s[2], 3+s[2], 4)
    def dr(s):
        return sum(s)-4+rk(tuple(k-i for k,i in zip(cap,s)))
    def flats(r):
        out = []
        for s in types:
            if all(s[i]==cap[i] or r(s[:i]+(s[i]+1,)+s[i+1:])>r(s) for i in range(3)):
                out.append((s,r(s)))
        return sorted(out, key=lambda z:z[1])
    def below(v,u):
        return prod(comb(j,i) for i,j in zip(v,u))
    fs = flats(rk)
    tab = Counter()
    for u,k in fs:
        if k==3:
            m = below(u,cap)
            for v,j in fs:
                if j==2:
                    tab[sum(v),sum(u)] += m*below(v,u)
    fs = flats(dr)
    pred = [[(j,k-l,m) for j,(v,l) in enumerate(fs[:i]) if (m:=below(v,u))]
            for i,(u,k) in enumerate(fs)]
    # For rank gap j, h_j=(1+...+x^j)/(1+x)^j at t=x/(1+x)^2.
    # D is the normalized bottom row of C^{-1}; the top contribution cancels in H*.
    def ev(t):
        h=[1,1]
        for j in range(2,n-3):
            h.append(h[-1]-t*h[-2])
        D=[1]
        for edges in pred[1:-1]:
            D.append(-sum(m*D[j]*(-1)**g*h[g] for j,g,m in edges))
        return sum(m*D[j]*(-1)**(g+1)*h[g-1] for j,g,m in pred[-1])
    z,p,m = ev(0),ev(1),ev(-1)
    assert (p-m)%2==0
    return tab,(z,(p-m)//2,(p+m)//2-z)

W = {}
for cell in cells:
    row,G = nested(*cell)
    assert row[cell]>0 and not any(v and k>cell for k,v in row.items())
    W[cell] = tuple(Q(G[i]-sum(v*W[k][i] for k,v in row.items() if k in W),row[cell])
                    for i in range(3))
print("n=9 map G=sum I[a,b]*W[a,b] (ascending gamma coefficients)")
for a in range(2,n-1):
    print(a,[tuple(map(str,W[a,b])) for b in range(a+1,n)])

def projective(q):
    pts=[v for v in product(range(q),repeat=4) if next((c for c in v if c),0)==1]
    ix={v:i for i,v in enumerate(pts)}
    def norm(v):
        k=pow(next(c for c in v if c),-1,q)
        return tuple(c*k%q for c in v)
    planes=[sum(1<<j for j,v in enumerate(pts) if sum(a*b for a,b in zip(w,v))%q==0)
            for w in pts]
    lines=set()
    for i,j in combinations(range(len(pts)),2):
        u,v=pts[i],pts[j]
        lines.add((1<<j)|sum(1<<ix[norm(tuple((a+t*b)%q for a,b in zip(u,v)))]
                              for t in range(q)))
    return pts,sorted(lines),planes

rng=random.Random(730903)
seen={}
groups=defaultdict(dict)
best=None
bestpair=None
def members(m):
    while m:
        u=m&-m
        yield u.bit_length()-1
        m-=u
for q in (2,3,5):
    pts,lines,planes=projective(q)
    def cases():
        if q==2:
            for ids in combinations(range(len(pts)),n):
                yield sum(1<<i for i in ids)
            return
        for rep in range(6500):
            p=rng.choice(planes)
            l=rng.choice([z for z in lines if z&p==z])
            P=set(members(p)); L=set(members(l)); E=set(range(len(pts)))
            if rep%4==0:
                ids=rng.sample(range(len(pts)),n)
            elif rep%4==1:
                k=rng.randint(3,min(7,len(L)))
                u=rng.randint(k,min(n-1,k+len(P-L)))
                ids=rng.sample(sorted(L),k)+rng.sample(sorted(P-L),u-k)+rng.sample(sorted(E-P),n-u)
            elif rep%4==2:
                p2=rng.choice([v for v in planes if v!=p and v&l==l])
                ids=rng.sample(list(members(p|p2)),n)
            else:
                l2=rng.choice([v for v in lines if not v&l])
                pool=set(members(l|l2))
                k=min(len(pool),rng.randint(6,n))
                ids=rng.sample(sorted(pool),k)+rng.sample(sorted(E-pool),n-k)
            yield sum(1<<i for i in ids)
    tested=0
    for s in cases():
        if any(s&p==s for p in planes):
            continue
        ls=[v for l in lines if (v:=s&l).bit_count()>=2]
        long=[v for v in ls if v.bit_count()>=3]
        ps=[v for p in planes if (v:=s&p).bit_count()>=3 and not any(v&l==v for l in long)]
        assert sum(comb(l.bit_count(),2) for l in ls)==comb(n,2)
        assert all((l&p).bit_count()<2 or l&p==l for p in ps for l in long)
        assert sum(comb(p.bit_count(),3)-sum(comb(l.bit_count(),3) for l in long if l&p==l)
                   for p in ps)==comb(n,3)-sum(comb(l.bit_count(),3) for l in long)
        tab=Counter((l.bit_count(),p.bit_count()) for l in ls for p in ps if l&p==l)
        sig=tuple(sorted(tab.items()))
        tested+=1
        if sig in seen: continue
        G=tuple(sum(v*W[k][i] for k,v in sig) for i in range(3))
        assert all(y.denominator==1 for y in G)
        A,B,C=G=tuple(map(int,G))
        disc=B*B-4*A*C
        ratio=Q(B*B,4*A*C)
        obj=(q,tuple(members(s)))
        seen[sig]=(G,ratio,obj)
        if best is None or ratio<best[0]: best=(ratio,G,disc,obj,sig)
        key=(tuple(sorted(Counter(l.bit_count() for l in ls).items())),
             tuple(sorted(Counter(p.bit_count() for p in ps).items())))
        for oldsig in groups[key]:
            oldG,oldratio,oldobj=seen[oldsig]
            spread=abs(oldratio-ratio)
            if spread and (bestpair is None or spread>bestpair[0]):
                bestpair=(spread,key,(oldG,oldobj,oldsig),(G,obj,sig))
        groups[key][sig]=obj
        if disc<=0:
            print("NONPOSITIVE DISCRIMINANT",disc,G,obj,sig)
    print("q, rank-four restrictions tested, cumulative distinct tables:",q,tested,len(seen))
print("Closest sampled quadratic (B^2/(4AC),G,discriminant,field and point indices,I):",best)
print("Same-margin groups with different tables:",sum(len(v)>1 for v in groups.values()))
print("Largest same-margin ratio change:",bestpair)
```
