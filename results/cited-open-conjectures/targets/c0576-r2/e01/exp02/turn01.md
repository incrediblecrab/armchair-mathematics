```python
from itertools import combinations, product, permutations
import numpy as np

def C2(x): return x*(x-1)//2
def C3(x): return x*(x-1)*(x-2)//6

# Twice the extreme fractional matchings: disjoint single edges and odd cycles.
# Their maximum weight is twice the empty-flag fractional cover cost.
def matchings(n, E):
    blocks = [(set(e), {i:2}) for i,e in enumerate(E)]
    for k in range(3,n+1,2):
        for S in combinations(range(n),k):
            for tail in permutations(S[1:]):
                cyc = (S[0],)+tail
                if cyc[1] > cyc[-1]: continue
                es = [tuple(sorted((cyc[j-1],cyc[j]))) for j in range(k)]
                if all(e in E for e in es):
                    blocks.append((set(S),{E.index(e):1 for e in es}))
    out = []
    def walk(start, used, w):
        out.append(w)
        for j in range(start,len(blocks)):
            S, vals = blocks[j]
            if S.isdisjoint(used):
                v = w.copy()
                for h,t in vals.items(): v[h] = t
                walk(j+1, used|S, v)
    walk(0,set(),[0]*len(E))
    return np.array(out, dtype=np.int64)

def scan(n,E,seed_a,seed_d,cmax,dmax):
    ds = np.array(list(product(range(dmax+1),repeat=len(E))),dtype=np.int64)
    cover = (np.max(ds@matchings(n,E).T,axis=1)+1)//2
    i,j = np.array(E).T
    load = np.array([ds[:,(i==v)|(j==v)].sum(axis=1) for v in range(n)]).T
    # In the height subfamily, every proper-top flag interval is feasible by
    # allocating each nonnegative increment to one newly available element.
    # Empty bottom/top E: allocate c_v per leg plus a fractional edge cover
    # by vertices. Singleton or cross-pair bottom: move all leg mass off
    # the flagged elements onto their mates. Full-leg bottom: all covering
    # planes partition the complement, giving exactly the load inequality.
    big = zeros = neg = 0
    best = None
    seed = None
    for cc in product(range(cmax+1),repeat=n):
        c = np.array(cc,dtype=np.int64)
        amin = np.maximum(cover+c.sum(),np.max(load + np.array([
            c[v]+sum(c[w] for w in range(n) if tuple(sorted((v,w))) in E)
            for v in range(n)]),axis=1))
        ci,cj = c[i],c[j]
        eq = (C3(ds)+(ci+cj)*C2(ds)+ci*cj*ds).sum(axis=1)
        ev = (ds**3+3*(ci+cj)*ds**2+6*ci*cj*ds).sum(axis=1)
        for off in range(4):
            a = amin+off
            q = C3(a-1) - (C3(c)-(c+1)*C2(c)).sum() - a*C2(c).sum() - eq
            v = a**3 - 3*a*(c*c).sum()+2*(c**3).sum()-ev
            valid = v>0
            big += int(valid.sum())
            zeros += int(np.sum(valid & (q==0)))
            neg += int(np.sum(valid & (q<0)))
            if np.any(valid):
                h = int(np.argmin(np.where(valid,q,2**60)))
                if best is None or q[h]<best[0]:
                    best = (int(q[h]),int(v[h]),int(a[h]),cc,ds[h].tolist())
            if not any(cc):
                h = np.ravel_multi_index(tuple(seed_d),(dmax+1,)*len(E))
                if a[h]==seed_a:
                    seed = (int(amin[h]), int(v[h]), int(q[h]))
    print("legs",n,"edges(0-based)",E,"cmax,dmax",cmax,dmax,
          "seed(amin,V,Q)",seed,"tested",len(ds)*(cmax+1)**n*4,
          "big,zero,negative",big,zeros,neg,"min(Q,V,a,c,d)",best,flush=True)

E4=[(0,1),(0,2),(0,3),(1,2),(1,3)]
E5=[(0,1),(0,2),(0,3),(1,2),(1,3),(3,4)]
scan(4,E4,2,[1,1,0,0,1],3,4)
scan(5,E5,3,[1]*6,2,3)
```
