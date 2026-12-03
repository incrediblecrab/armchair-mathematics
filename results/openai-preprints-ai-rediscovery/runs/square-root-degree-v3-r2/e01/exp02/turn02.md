```python
from itertools import product
from collections import defaultdict, Counter
from math import comb

D = [tuple((-1)**(k-i)*comb(k,i) for i in range(k+1)) for k in range(5)]
def diff(v,k):
    return sum(a*b for a,b in zip(D[k],v))

rows = defaultdict(list)
for r in product(range(2),repeat=5):
    q = tuple(diff(r,k) for k in range(5))
    rows[q[4]].append((r,q))

L = []
for t,h in product(rows,range(-4,5)):
    for rr in product(*(rows.get(t+i*h,()) for i in range(5))):
        coeff = {(p,q):diff([v[1][q] for v in rr],p)
                 for p,q in product(range(5),repeat=2) if p+q >= 3}
        if any(w for (p,q),w in coeff.items() if p+q>5):
            continue
        def level(k):
            return tuple(w for (p,q),w in sorted(coeff.items()) if p+q==k)
        L.append((level(5),level(4),level(3),tuple(v[0] for v in rr)))
assert len(L)==len({r for _,_,_,r in L})==78

by54, by543 = defaultdict(list), defaultdict(list)
scores = {}
for i,(v,w,x,r) in enumerate(L):
    by54[v,w].append(i)
    by543[v,w,x].append(i)
    for a in range(4):
        # The omitted z=1 slice contributes exactly as much as z=0.
        scores[a,i] = 2*comb(3,a)*sum(
            comb(4,b)*comb(4,c)*(2*r[b][c]-1)*(12-2*(a+b+c))
            for b,c in product(range(5),repeat=2))

# Last four coordinates and z form a symmetric block of five exactly when
# entries with equal combined weight agree across z=0 and z=1.
merge = {(i,j) for i,(_,_,_,r) in enumerate(L) for j,(_,_,_,s) in enumerate(L)
         if all(r[b][c]+s[4-b][5-c]==1 for b in range(5) for c in range(1,5))}
hist = {p:Counter() for p in ("3,4,4,1","3,4,5")}
winner = {}
for a,(v,w0,x0,_) in enumerate(L):
    for b,(v1,w1,x1,_) in enumerate(L):
        if v1!=v:
            continue
        # The degree-4 level is affine across the four layers; the
        # degree-3 level is quadratic. Lower levels are unrestricted.
        w2 = tuple(2*y-x for x,y in zip(w0,w1))
        w3 = tuple(3*y-2*x for x,y in zip(w0,w1))
        for c in by54[v,w2]:
            x2 = L[c][2]
            x3 = tuple(x-3*y+3*z for x,y,z in zip(x0,x1,x2))
            for d in by543[v,w3,x3]:
                ids = (a,b,c,d)
                M = sum(scores[j,i] for j,i in enumerate(ids))
                for p in hist:
                    if p=="3,4,5" and not ((a,d) in merge and (b,c) in merge):
                        continue
                    hist[p][M]+=1
                    if p not in winner or M>winner[p][0]:
                        winner[p]=(M,ids)
for p,H in hist.items():
    M,ids=winner[p]
    assert H==Counter({-s:n for s,n in H.items()})
    print(p,"total",sum(H.values()),"max M",M,"number attaining",H[M],
          "wins",sum(n for s,n in H.items() if s>0 and s*s>5*4**12))
    print("extremizer z=0 (row masks with bit c at position c):",
          [[sum(x<<c for c,x in enumerate(row)) for row in L[i][3]] for i in ids])
    print("score frequencies",sorted(H.items()))
```
