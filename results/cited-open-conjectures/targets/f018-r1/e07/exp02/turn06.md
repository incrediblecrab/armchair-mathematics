```python
from math import comb, gcd
from functools import lru_cache
from collections import Counter, defaultdict

def C(n, i):
    return comb(n, i) if 0 <= i <= n else 0

@lru_cache(maxsize=60000)
def table(m, t, S, D, ell, n):
    if not (0 <= S <= m+3 and 0 <= D <= 3 and 0 <= t <= m+3):
        return ()
    out = Counter()
    for j in range(4-ell):
        a = C(m,S-j)*sum(C(3-j,l)*C(j,D-l)*C(m-S+j+l,t)
                         for l in range(4-j))
        for p in range(ell,4-j):
            w = a*C(2,ell)*C(3-ell,j)*C(3-ell-j,p-ell)
            if w:
                for i in range(n-j-p+1):
                    out[j+i,p] += w*C(n-j-p,i)
    return tuple((g,p,w) for (g,p),w in out.items())

# For each pair of small tables fix total indices g+g',p+p'.
# In each group compute the minimum M^2/LR prefix-mass ratio
# over all rectangles anchored at zero in the two distance coordinates.
def prefix_min(M,L,R,ds,dh):
    groups = defaultdict(dict)
    for typ,A,B,es,eh in ((0,M,M,0,0),(1,L,R,ds,dh)):
        for g,p,w in A:
            for G,P,W in B:
                cells = groups[g+G,p+P]
                key = (abs(G-g+2*es),abs(P-p+2*eh))
                pair = cells.get(key)
                if pair is None:
                    pair = cells[key] = [0,0]
                pair[typ] += w*W
    best = None
    for gp,cells in groups.items():
        xs = sorted({x for x,y in cells})
        ys = sorted({y for x,y in cells})
        a,b = [0]*len(ys),[0]*len(ys)
        for x in xs:
            aa=bb=0
            for i,y in enumerate(ys):
                v,w = cells.get((x,y),(0,0))
                aa+=v
                bb+=w
                a[i]+=aa
                b[i]+=bb
                if b[i] and (best is None or a[i]*best[1]<b[i]*best[0]):
                    best=(a[i],b[i],gp,x,y)
    assert best is not None
    return best

grand=0
for m in (24,30):
    for direction in ("14","07","04","13","46","06"):
        dn=int(direction=="46")
        limit=3+dn
        ds=int(direction in ("04","13","46"))
        dh=-int(direction=="07")
        dt=int(direction=="13")
        dS=int(direction in ("07","46"))
        dD=int(direction in ("07","14","46"))
        de=int(direction not in ("07","14"))
        best=None
        count=0
        for ell in ((0,1,2) if not de else (1,)):
            for n in range(limit+1):
                for S in range((m+3 if n==limit else n)+1):
                    for D in (range(1,3) if dD else range(4)):
                        for t in range(m+4):
                            L=table(m,t+dt,S+dS,D+dD,ell-de,n+dn)
                            R=table(m,t-dt,S-dS,D-dD,ell+de,n-dn)
                            if not L or not R:
                                continue
                            M=table(m,t,S,D,ell,n)
                            a,b,*which=prefix_min(M,L,R,ds,dh)
                            count+=1
                            if best is None or a*best[1]<b*best[0]:
                                z=gcd(a,b)
                                best=(a//z,b//z,(ell,n,S,D,t),which)
        grand+=count
        print("m, dir, classes, uniform prefix bound, attaining prefix:",
              m,direction,count,best[:2],best[2:],flush=True)
print("total classes",grand)
print("independent Ptolemy cross-check size",sum((257064,105801,449577,184185)))
```

