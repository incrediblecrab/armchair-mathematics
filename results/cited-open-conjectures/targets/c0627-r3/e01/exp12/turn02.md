```python
from itertools import permutations, product
from collections import Counter
from math import comb, factorial, prod
import numpy as np
import networkx as nx

# All dyadic q >= 16: work in units of q/8. An intact basis type
# supplies 6 units and an intact edge supplies 3. Erased types supply 0.
# Test EVERY pattern with 2*(erased bases) + (erased edges) <= 9.
# By monotonicity it suffices to attain equality, adding edge erasures.
A = np.array(list(product(range(7), repeat=5)), dtype=np.int16)
B = np.array(list(product(range(5), repeat=6)), dtype=np.int16)

def graphs(ar, ac, b):
    # First ar rows and first ac columns have their basis types erased.
    # A column mask records erased edges. Quotient by color-preserving
    # row permutations and sort column masks within each color.
    rowmaps = []
    for p in permutations(range(5)):
        if set(p[:ar]) != set(range(ar)):
            continue
        rowmaps.append(tuple(sum(((z >> i) & 1) << p[i] for i in range(5))
                             for z in range(32)))
    def images(g):
        return {tuple(sorted(t[z] for z in g[:ac])) +
                tuple(sorted(t[z] for z in g[ac:])) for t in rowmaps}
    level = {(0,)*6}
    for _ in range(b):
        raw = set()
        for g in level:
            for j in range(6):
                for i in range(5):
                    if not (g[j] >> i) & 1:
                        h = list(g)
                        h[j] |= 1 << i
                        raw.add(tuple(sorted(h[:ac])) + tuple(sorted(h[ac:])))
        level = set()
        while raw:
            orbit = images(raw.pop())
            level.add(min(orbit))
            raw.difference_update(orbit)
    def orbit_size(g):
        col_stabilizer = prod(factorial(n) for part in (g[:ac],g[ac:])
                              for n in Counter(part).values())
        return len(images(g))*factorial(ac)*factorial(6-ac)//col_stabilizer
    assert sum(map(orbit_size, level)) == comb(30,b)
    return sorted(level)

def profiles(P, lo, hi):
    ok = np.all(lo <= hi, axis=1)
    p,l,r = P[ok],lo[ok],hi[ok]
    return p,l,r,p.sum(1),l.sum(1),r.sum(1)

def best(data, T, margin, m):
    p,l,r,s,ls,rs = data
    ix = np.flatnonzero((ls<=T) & (T<=rs))
    scores = np.abs(m*(l[ix].astype(np.int32)+r[ix])-2*T*margin).sum(1)
    out = {}
    for k in np.unique(s[ix]):
        ids = np.flatnonzero(s[ix]==k)
        pick = ids[np.argsort(scores[ids],kind="stable")[:5]]
        out[int(k)] = [(int(scores[j]),int(ix[j])) for j in pick]
    return out

def integral_flow(M,T,rl,ru,cl,cu):
    g = nx.DiGraph()
    dem = [-T]+[0]*11+[T]
    def arc(a,b,l,r):
        l,r = int(l),int(r)
        dem[a] += l
        dem[b] -= l
        g.add_edge(a,b,capacity=r-l)
    for i in range(5):
        arc(0,i+1,rl[i],ru[i])
        for j in range(6):
            if M[i,j]:
                arc(i+1,6+j,0,M[i,j])
    for j in range(6):
        arc(j+6,12,cl[j],cu[j])
    nx.set_node_attributes(g,dict(enumerate(dem)),"demand")
    try:
        _, f = nx.network_simplex(g)
    except nx.NetworkXUnfeasible:
        return None
    return np.array([[f[i+1].get(6+j,0) for j in range(6)] for i in range(5)])

def witness(g, ar, ac):
    u = np.array([0]*ar+[6]*(5-ar))
    v = np.array([0]*ac+[6]*(6-ac))
    M = np.array([[0 if (z>>i)&1 else 3 for z in g] for i in range(5)])
    R,C,m = M.sum(1),M.sum(0),int(M.sum())
    a = profiles(A,np.maximum(0,4*A-u//2),np.minimum(R,4*A))
    b = profiles(B,4*B,np.minimum(C,4*B+v//2))
    for ell in sorted(range(min(11,m//8)+1),
                      key=lambda x: abs(x*(m+u.sum()+v.sum())-11*m)):
        T = 8*ell
        aa,bb = best(a,T,R,m),best(b,T,C,m)
        pairs = sorted((s+t,i,j) for k,entries in aa.items() for s,i in entries
                       for t,j in bb.get(k+ell-11,()))
        for _,i,j in pairs[:50]:
            Z = integral_flow(M,T,a[1][i],a[2][i],b[1][j],b[2][j])
            if Z is None:
                continue
            x,y = 8*a[0][i]-2*Z.sum(1),2*Z.sum(0)-8*b[0][j]
            coords = np.r_[x+2*Z.sum(1),y-2*Z.sum(0)]
            coords[0] += 2*Z.sum()
            assert np.all((0<=x)&(x<=u)) and np.all((0<=y)&(y<=v))
            assert np.all((0<=Z)&(Z<=M)) and Z.sum()==T
            assert x.sum()+y.sum()+Z.sum()==88 and np.all(coords%8==0)
            return ell, x.tolist(), y.tolist(), Z.tolist(), (coords//8).tolist()
    return None

tot = labeled = 0
miss = []
hist = Counter()
for erased_bases in range(5):
    be = 9-2*erased_bases
    subtotal = passed = 0
    for ar in range(erased_bases+1):
        ac = erased_bases-ar
        gg = graphs(ar,ac,be)
        subtotal += len(gg)
        labeled += comb(5,ar)*comb(6,ac)*comb(30,be)
        for g in gg:
            w = witness(g,ar,ac)
            if w is None:
                miss.append((ar,ac,g))
            else:
                passed += 1
                hist[w[0]] += 1
                if erased_bases == 4 and ar == 2 and g == gg[0]:
                    print("sample: ar,ac,erased column masks,ell,x,y,Z,coords/8",
                          ar,ac,g,*w,flush=True)
    tot += subtotal
    print("erased bases, edges, inequivalent patterns, certified:",
          erased_bases,be,subtotal,passed,flush=True)
print("total orbits, labeled boundary patterns, ell histogram, unresolved:",
      tot,labeled,sorted(hist.items()),len(miss))
print("first unresolved (not certificates of infeasibility):",miss[:10])
```
