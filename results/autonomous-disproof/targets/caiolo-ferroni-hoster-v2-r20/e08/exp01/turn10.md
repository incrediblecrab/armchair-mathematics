```python
from collections import Counter
from fractions import Fraction
from itertools import combinations

# Test the plane averaging mechanism on orthogonal point sets in PG(4,q).
# In particular the parabolic quadric has both conic plane sections and
# sections containing full lines. Their local point ratios are different.
# Type (s,d,b): radical dimension s, nonsingular rank d, determinant sign b.
def orthogonal_test(q):
    neg = 1 if q % 4 == 1 else -1
    def proj(k):
        return (q**k-1)//(q-1)
    def hypers(u):
        s,d,b = u
        out = Counter()
        if s:
            out[s-1,d,b] += proj(s)*q**d
        if d:
            eta = b*neg**((d-1)//2 if d%2 else d//2)
            v = q**(d-1)
            zero = v if d%2 else v+(q-1)*eta*q**((d-2)//2)
            if zero>1:
                out[s+1,d-2,b*neg] += (zero-1)//(q-1)
            for sign in (-1,1):
                nt = v+(eta*sign*q**((d-1)//2) if d%2 else -eta*q**((d-2)//2))
                assert nt%2==0
                if nt:
                    out[s,d-1,b*sign] += nt//2
        assert sum(out.values())==proj(s+d)
        return out

    top = (0,5,1)
    levels = [[] for _ in range(6)]
    levels[5] = [top]
    H,D = {},{}
    for k in range(5,0,-1):
        for u in levels[k]:
            H[u]=hypers(u)
        levels[k-1]=sorted({h for u in levels[k] for h in H[u]})
    bot, = levels[0]
    D[bot]={bot:1}
    for k in range(1,6):
        for u in levels[k]:
            z=Counter()
            for h,m in H[u].items():
                for v,c in D[h].items():
                    z[v]+=m*c
            for v,c in z.items():
                div=proj(k-v[0]-v[1])
                assert c%div==0
                z[v]=c//div
            z[u]=1
            D[u]=z

    signs={v:(v[2] if v[1] else 0) for v in levels[1]}
    results={}
    for S in ((0,),(-1,),(1,),(-1,1),(0,-1),(0,1),(-1,0,1)):
        pts={u:sum(D[u].get(v,0) for v in levels[1] if signs[v] in S)
             for layer in levels for u in layer}
        live={bot}
        for layer in levels[1:]:
            live.update(u for u in layer if all(pts[h]<pts[u] for h in H[u]))
        assert top in live
        lo={bot:1}
        for layer in levels[1:]:
            for u in layer:
                if u in live:
                    lo[u]=-sum(D[u].get(v,0)*l for v,l in lo.items())
        # hi[v] sums mu(v',top) over all v' of type v (not per flat).
        hi={top:1}
        for layer in reversed(levels[:-1]):
            for v in layer:
                if v in live:
                    hi[v]=-sum(D[u].get(v,0)*l for u,l in hi.items())
        A=abs(lo[top])
        assert A==abs(hi[bot])
        W=[sum(abs(lo[v]*hi[v]) for v in layer if v in live) for layer in levels]
        U,V,T=W[1:4]
        planes=[f for f in levels[3] if f in live]
        uf={f:sum(D[f].get(l,0)*pts[l] for l in levels[2] if l in live)-pts[f]
            for f in planes}
        J=sum(uf[f]*abs(hi[f]) for f in planes)
        n=pts[top]
        w0=Fraction()
        w1=Fraction()
        a0=Fraction()
        for h in levels[4]:
            if h not in live: continue
            nh=pts[h]
            for f in planes:
                weight=D[top].get(h,0)*D[h].get(f,0)*(n-nh)*(nh-pts[f])
                a0+=Fraction(weight*abs(lo[f]),n*nh)
                w0+=Fraction(weight*uf[f],n*nh)
                w1+=Fraction(weight*uf[f],(n-1)*(nh-1))
        assert a0==A and w1==U
        ratio=Fraction(U*T,A*J)
        pg=Fraction(proj(5),q*q*proj(3))
        B,C=U+V+T-3*A,J-U-T+A
        results[S]=(n,(A,U,V,T,J),ratio,ratio/pg,w0*T/(A*J),B*B-4*A*C)
    return results

qs=(3,5,7,9,11,13,17,19,23,25,27,31,49,81,101,243,729,2187)
data={q:orthogonal_test(q) for q in qs}
for S in data[3]:
    row=data[3][S]
    print("norm classes, q=3 points, flags, quotient, discriminant:",
          S,row[0],row[1],row[2],row[5])
    for j,label in ((2,"inequality"),(3,"relative to full PG"),(4,"uninflated average")):
        vs=[data[q][S][j] for q in qs]
        m=min(vs)
        print(label,"(<1,=1,>1):",tuple(sum((v>1)-(v<1)==s for v in vs) for s in (-1,0,1)),
              "min:",m,"at q:",qs[vs.index(m)])
    if any(data[q][S][2]<1 for q in qs):
        q=next(q for q in qs if data[q][S][2]<1)
        print("FAILED actual averaging:",q,S,data[q][S],flush=True)

# Check the q=3 quadric directly in coordinates with no group-type counting.
p=3
from itertools import product
vs=[v for v in product(range(p),repeat=5) if next((i for i in v if i),0)==1]
s=sum(1<<j for j,v in enumerate(vs) if sum(i*i for i in v)%p==0)
hs=[sum(1<<j for j,v in enumerate(vs) if sum(i*k for i,k in zip(v,h))%p==0) for h in vs]
spaces={(1<<len(vs))-1}
for h in hs: spaces.update([h&u for u in spaces])
rk={}
for k in range(6):
    for u in spaces:
        if u.bit_count()==(p**k-1)//(p-1): rk.setdefault(u&s,k)
fs=sorted(rk,key=rk.get)
lo,hi={},{}
for f in fs: lo[f]=1 if not f else -sum(m for g,m in lo.items() if f&g==g)
for f in reversed(fs): hi[f]=1 if f==s else -sum(m for g,m in hi.items() if f&g==f)
w=[abs(lo[s])]+[sum(abs(lo[f]*hi[f]) for f in fs if rk[f]==k) for k in (1,2,3)]
w.append(sum(abs(hi[f])*(sum(l.bit_count() for l in fs if rk[l]==2 and f&l==l)-f.bit_count())
             for f in fs if rk[f]==3))
assert tuple(w)==data[3][(0,)][1]
print("Coordinate check: columns are normalized nonzero v in F3^5 with sum(v_i^2)=0;",
      "rank counts:",[sum(k==j for k in rk.values()) for j in range(6)],"flags:",w)
```
