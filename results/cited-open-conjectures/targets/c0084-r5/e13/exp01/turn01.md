```python
from collections import Counter, defaultdict
from itertools import combinations

E = (1, 2, 3)

def mul(a, b):
    return tuple(a[abs(k)-1] * (1 if k > 0 else -1) for k in b)

def refl(r):
    n = sum(c*c for c in r)
    out = []
    for i in range(3):
        v = tuple((n if i == k else 0) - 2*r[i]*r[k] for k in range(3))
        k, = [k for k in range(3) if v[k]]
        assert abs(v[k]) == n
        out.append((k+1) if v[k] > 0 else -(k+1))
    return tuple(out)

def cross(a, b):
    return tuple(a[(i+1)%3]*b[(i+2)%3] - a[(i+2)%3]*b[(i+1)%3] for i in range(3))

def dot(a, b):
    return sum(x*y for x,y in zip(a,b))

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def mask(it):
    return sum(1 << i for i in set(it))

def cone_certificate(v, roots):
    if not any(v):
        return None
    for a,b in combinations(roots, 2):
        n = cross(a,b)
        den = dot(n,n)
        if not den or dot(v,n):
            continue
        p, q = dot(cross(v,b),n), dot(cross(a,v),n)
        if min(p,q) >= 0 and p % den == q % den == 0:
            return (p//den, a, q//den, b)
    return None

def run(product):
    name = "B2xA1" if product else "B3"
    sr = [(1,-1,0), (0,1,0) if product else (0,1,-1), (0,0,1)]
    S = list(map(refl,sr))
    W, idx, L, parent = [E], {E:0}, [0], [None]
    for i,a in enumerate(W):
        for j,s in enumerate(S):
            b = mul(a,s)
            if b not in idx:
                idx[b] = len(W)
                W.append(b)
                L.append(L[i]+1)
                parent.append((i,j))
    N = len(W)
    assert N == (16 if product else 48)
    rs = [[idx[mul(a,s)] for s in S] for a in W]
    desc = [mask(j for j in range(3) if L[row[j]] < L[i]) for i,row in enumerate(rs)]
    down = [1]
    for i in range(1,N):
        p,j = parent[i]
        down.append(down[p] | mask(rs[z][j] for z in bits(down[p])))
    up = [mask(z for z in range(N) if down[z] >> i & 1) for i in range(N)]
    B = [(1,0,0),(0,1,0),(0,0,1)]
    for i,j in ([(0,1)] if product else combinations(range(3),2)):
        for sign in (-1,1):
            B.append(tuple(int(k==i) + sign*int(k==j) for k in range(3)))
    C = [tuple(2*c for c in r) if dot(r,r)==1 and not (product and r==(0,0,1)) else r for r in B]
    T = [refl(r) for r in B]
    act = [[idx[mul(t,a)] for t in T] for a in W]
    nbr = [mask(row) for row in act]
    assert all((nbr[u] & down[u]).bit_count()==L[u] for u in range(N))
    stats, heights, examples = Counter(), Counter(), {}
    projected, decisive, failures = set(), set(), set()
    for j in range(3):
        tops = [u for u in range(N) if desc[u] >> j & 1]
        ideals = {0}
        for v in tops:
            ideals.update([I | down[v] for I in ideals])
        print(name, "j",j+1,"stable ideals incl empty",len(ideals))
        exchange = []
        for u in tops:
            g = act[u].index(rs[u][j])
            for a,y in enumerate(act[u]):
                if L[y] <= L[u] or desc[y] >> j & 1:
                    continue
                normal = cross(B[g], B[a])
                assert any(normal)
                P = [i for i,r in enumerate(B) if not dot(normal,r)]
                m = len(P)
                assert m in (3,4)
                def plen(z):
                    return sum(L[act[z][i]] < L[z] for i in P)
                b, = [i for i in P if i != a and plen(act[u][i]) == plen(y)]
                z = act[u][b]
                assert desc[z] >> j & 1 and (down[z] >> u & 1) and (down[rs[y][j]] >> z & 1)
                outside_y = mask(act[y][i] for i in range(len(T)) if i not in P)
                outside_z = mask(act[z][i] for i in range(len(T)) if i not in P)
                exchange.append((u,y,z,a,b,g,P,outside_y,outside_z))
        for I in sorted(ideals):
            maxima = mask(v for v in tops if I >> v & 1 and (up[v] & I)==1<<v)
            for u,y,z,a,b,g,P,oy,oz in exchange:
                if not I >> y & 1:
                    continue
                assert I >> z & 1
                m = len(P)
                d = (I & nbr[u]).bit_count()
                dy, dz = (I & nbr[y]).bit_count(), (I & nbr[z]).bit_count()
                cy, cz = (I & oy).bit_count(), (I & oz).bit_count()
                assert dy-cy == dz-cz
                V = list(bits(maxima & up[u]))
                assert V
                pure = all(L[v]==d for v in V)
                delta = cz-cy
                key = ("A2" if m==3 else "B2", "axis-j" if dot(B[g],B[g])==1 else "pair-j")
                stats[key,"all",delta] += 1
                if not pure:
                    continue
                stats[key,"pure",delta] += 1
                if dy>d:
                    stats[key,"pure & old degree>base",delta] += 1
                for orient,R in [("B",B),("C",C)]:
                    diff = tuple(c-e for c,e in zip(R[a],R[b]))
                    ok = cone_certificate(diff,[R[i] for i in P]) is not None
                    heights[key,orient,ok] += 1
                    if not ok:
                        examples.setdefault(("height failure",key,orient),
                                            (W[u],j+1,W[y],W[z],R[a],R[b],list(map(W.__getitem__,bits(maxima)))))
                if delta >= 0:
                    continue
                ex = dict(j=j+1, maxima=[W[v] for v in bits(maxima)], above=[W[v] for v in V],
                          u=W[u], y=W[y], replacement=W[z], B_labels=(B[a],B[b]),
                          degrees=(d,dy,dz), outside=(cy,cz))
                ekey = ("pure drop",key,dy>d,len(list(bits(maxima)))==1)
                if ekey not in examples or (d,I.bit_count()) < examples[ekey][0]:
                    examples[ekey] = ((d,I.bit_count()),ex)
                for v in V:
                    projected.add((v,u,y,z))
                    K = down[v]
                    degree = lambda h: (K & nbr[h]).bit_count()
                    assert degree(u)==L[v] and K >> y & 1 and K >> z & 1
                    if degree(y) <= L[v]:
                        continue
                    J = desc[u] & desc[v]
                    assert J >> j & 1
                    eligible = tuple((B[i],W[h],degree(h)) for i,h in enumerate(act[u])
                                     if L[h]>L[u] and K >> h & 1 and (desc[h] & J)==J)
                    decisive.add((v,u))
                    if not any(dh>L[v] for _,_,dh in eligible):
                        failures.add((W[v],L[v],W[u],tuple(i+1 for i in bits(J)),W[y],degree(y),eligible))
                    else:
                        examples.setdefault(("principal with positive old witness",key),
                            dict(w=W[v],length=L[v],x=W[u],J=[i+1 for i in bits(J)],
                                 y=W[y],replacement=W[z],degrees=(degree(u),degree(y),degree(z)),
                                 eligible=eligible))
    print(name, "outside degree differences (counts):")
    for key in sorted({k for k,stage,n in stats}):
        print(key, {stage: {n:c for (k,s,n),c in sorted(stats.items()) if k==key and s==stage}
                    for stage in ("all","pure","pure & old degree>base")})
    print("integer positive-plane-cone tests, per orientation:",dict(sorted(heights.items())))
    for k,v in examples.items():
        print(k,v)
    print("drop-targeted principal (w,u,y,z):",len(projected),
          "distinct decisive (w,u) with positive old witness:",len(decisive),
          "certified counterexamples:",sorted(failures))

run(False)
run(True)
```
