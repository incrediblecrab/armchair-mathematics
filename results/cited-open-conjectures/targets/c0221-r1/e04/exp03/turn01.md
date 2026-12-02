```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from math import prod

@cache
def basis(m, u, v):
    r = m - 1
    s, rem = divmod(u + v - 4*r, m)
    if s < 0 or rem:
        return ()
    out = []
    # Enumerate in (column total, y exponent) order, then store in (x,y) order.
    for a in range(s//4 + 1):
        for b in range(a, (s-a)//3 + 1):
            for c in range(b, (s-a-b)//2 + 1):
                levels = (a, b, c, s-a-b-c)
                h = tuple(r+m*t for t in levels)
                def fill(j, left, ys):
                    low = ys[-1]+1 if j and h[j] == h[j-1] else 0
                    low = max(low, left-sum(h[j+1:]))
                    for y in range(low, min(left, h[j])+1):
                        z = ys+(y,)
                        if j == 3:
                            assert y == left
                            out.append(tuple(sorted((H-Y, Y) for H,Y in zip(h,z))))
                        else:
                            fill(j+1, left-y, z)
                fill(0, v, ())
    assert len(out) == len(set(out))
    return tuple(sorted(out))

def stack(m,s):
    D = 4*(m-1)+m*s
    v = D//2
    u = D-v
    src = basis(m,u,v)
    ix = {A:i for i,A in enumerate(src)}
    for k in range(1,s+1):
        for dx in range(max(0,k*m-v), min(u,k*m)+1):
            d = (dx,k*m-dx)
            for B in basis(m,u-d[0],v-d[1]):
                row = []
                for j,(x,y) in enumerate(B):
                    P = (x+d[0],y+d[1])
                    if P in B:
                        continue
                    L = B[:j]+(P,)+B[j+1:]
                    sign = (-1)**sum(P > T for T in B[j+1:])
                    row.append((ix[tuple(sorted(L))],sign,(x+y-(m-1))//m))
                assert len(row) == len({i for i,_,_ in row})
                yield d,B,row

def shift(e,a,b):
    e = list(e)
    e[a] += 1
    e[b] -= 1
    return tuple(e)

def run(m,s):
    r = m-1
    D = 4*r+m*s
    src = basis(m,D-D//2,D//2)
    adj = [[] for _ in src]
    edges = []
    sizes = Counter()
    for d,B,row in stack(m,s):
        sizes[len(row)] += 1
        if len(row) != 2:
            continue
        (i,si,a),(j,sj,b) = row
        h = len(edges)
        edges.append((i,j,-si*sj,a,b,d,B))
        adj[i].append((j,h,a,b))
        adj[j].append((i,h,b,a))

    # Each tree potential is sign times a Laurent monomial in the distinct
    # linear factors 1+q*(r+m*t). Thus this checks formal q as well as 0 and 1.
    pot = {}
    root = {}
    parent = {}
    tree = set()
    for i in range(len(src)):
        if not adj[i] or i in pot:
            continue
        root[i] = i
        pot[i] = (1,(0,)*(s+1))
        todo = [i]
        while todo:
            z = todo.pop()
            sig,ex = pot[z]
            for w,h,a,b in adj[z]:
                if w not in pot:
                    tree.add(h)
                    root[w] = i
                    parent[w] = (z,h)
                    pot[w] = (sig*edges[h][2],shift(ex,a,b))
                    todo.append(w)

    neg = set()
    changed = defaultdict(list)
    counts = Counter()
    for h,(i,j,sg,a,b,d,B) in enumerate(edges):
        if h in tree:
            continue
        si,ei = pot[i]
        sj,ej = pot[j]
        sign = si*sg*sj
        exp = tuple(x-y for x,y in zip(shift(ei,a,b),ej))
        if sign < 0:
            neg.add(root[i])
            counts["inconsistent_at_zero"] += 1
        elif any(exp):
            ratio = prod(Fraction(1+r+m*t)**n for t,n in enumerate(exp))
            changed[root[i]].append((h,ratio,exp))
            counts["new_formal"] += 1
            counts["new_at_one"] += int(ratio != 1)
        else:
            counts["identity_formally"] += 1

    possible = sorted(set(changed)-neg)
    print(f"m={m} s={s} weight={(D-D//2,D//2)} source={len(src)} "
          f"rows_by_size={dict(sorted(sizes.items()))} "
          f"edge_vertices={len(pot)} components_with_edges={len(set(root.values()))} "
          f"chords={len(edges)-len(tree)} unequal_factor_edges="
          f"{sum(a!=b for _,_,_,a,b,_,_ in edges)}", flush=True)
    print(" fundamental_cycles=",dict(counts),"classically_bad_components=",len(neg),
          "newly_killed_components=",len(possible),
          "newly_killed_coordinates=",sum(root[z] in possible for z in root), flush=True)
    if possible:
        R = possible[0]
        h,ratio,exp = min(changed[R],key=lambda item:item[1]==1)
        i,j = edges[h][:2]
        def path(z):
            p = []
            while z in parent:
                z,e = parent[z]
                p.append(e)
            return p
        p1,p2 = path(i),path(j)
        while p1 and p2 and p1[-1] == p2[-1]:
            p1.pop()
            p2.pop()
        cycle = [h]+p2+list(reversed(p1))
        print(" witness_coordinate=",src[i],"ratio_at_one=",ratio,
              "formal_factor_exponents=",exp,
              "cycle_rows_(d,B)=",[(edges[e][5],edges[e][6]) for e in cycle],flush=True)

for m in (3,4):
    for s in (4,5,6):
        run(m,s)
```
