```python
from itertools import combinations
from collections import defaultdict, Counter
from math import comb, prod
from sympy import primitive_root, isprime

# At h=k-3 the elementary bound from the k-1 chords through one
# vertex is weakest relative to the bound from adding a nonincident chord.
for k in (4, 6, 8, 10, 12, 18, 22):
    h = k-3
    p = k*h+1
    assert isprime(p)
    g = int(primitive_root(p))
    inv = [0]+[pow(i,-1,p) for i in range(1,p)]
    H = [pow(g,k*j,p) for j in range(h)]
    u = [pow(g,h*j,p) for j in range(k)]
    roots = {pow(t,h,p):t for t in range(1,p)}

    def norm(x,y,z):
        x,y,z = x%p,y%p,z%p
        a = inv[x or y or z]
        assert a
        return (a*x%p,a*y%p,a*z%p)

    edges = list(combinations(range(k),2))
    eid = {e:i for i,e in enumerate(edges)}
    lines = [(u[i]*u[j]%p, (-u[i]-u[j])%p) for i,j in edges]
    at = defaultdict(set)
    for a,b,c,d in combinations(range(k),4):
        for e,f in [((a,b),(c,d)),((a,c),(b,d)),((a,d),(b,c))]:
            i,j = eid[e],eid[f]
            A,B = lines[i]
            C,E = lines[j]
            at[norm(B-E,C-A,A*E-B*C)].update((i,j))
    rows = []
    for (x,y,z), es in at.items():
        row = []
        for n in es:
            i,j = edges[n]
            den,num = (y-u[j]*x)%p,(y-u[i]*x)%p
            assert den and num
            row.append((n,pow(num*inv[den]%p,h,p)))
        rows.append(row)

    def evaluate(gamma, direct=False):
        ratio = [gamma[j]*inv[gamma[i]]%p for i,j in edges]
        D = k+h*comb(k,2)-sum(max(0,sum(ratio[n]==v for n,v in row)-1)
                               for row in rows)
        c = [roots[v] for v in gamma]
        ray = [norm(1,t,t*t) for t in u]
        chord = []
        for i,j in edges:
            r = c[j]*inv[c[i]]%p
            chord.append({norm(1-r*t,u[i]-r*t*u[j],u[i]**2-r*t*u[j]**2)
                          for t in H})
        union = set.union(*chord)
        assert not union.intersection(ray) and D == k+len(union)
        star = set.union(*(chord[eid[0,j]] for j in range(1,k)))
        extra = chord[eid[1,2]]
        overlap = len(star & extra)
        assert len(star)==(k-1)*h and len(extra)==h and overlap<=k-3
        assert D >= k+len(star | extra) == p+k-1-overlap
        if direct:
            S = [(0,0,0)]+[(s*t%p,s*t*x%p,s*t*x*x%p)
                            for s,x in zip(c,u) for t in H]
            det = prod(c[:3])*prod(u[j]-u[i] for i,j in combinations(range(3),2))%p
            assert len(set(S))==p and det
            directions = {norm(b[0]-a[0],b[1]-a[1],b[2]-a[2])
                          for a,b in combinations(S,2)}
            assert directions == union | set(ray)
        return D,overlap

    def scaled(G):
        return tuple(v*inv[G[0]]%p for v in G)

    base = [scaled(G) for G in ([1]*k,u,[pow(x,-h,p) for x in u])]
    counts = [evaluate(G,True)[0] for G in base]
    rec = defaultdict(list)
    for t in range(2,p-1):  # all nonzero parameters other than +/-1 (poles)
        G = scaled([x*pow((pow(x,k//2,p)-t)%p,-h,p)%p for x in u])
        rec[G].append(t)
    rr = {G:evaluate(G) for G in rec}
    win = min(rr,key=lambda G:(rr[G][0],rec[G][0]))
    assert evaluate(win,True)==rr[win]
    print(f"p={p} k={k} h={h} D(common,monomial,reversed)={counts} "
          f"reciprocal_D_hist_over_parameters="
          f"{dict(sorted(Counter(rr[G][0] for G in rec for t in rec[G]).items()))} "
          f"best_reciprocal_parameter={rec[win][0]} "
          f"star_extra_overlap_at_best={rr[win][1]}/{h}",flush=True)
```
