```python
from itertools import combinations
from functools import lru_cache
from collections import Counter

# Each factor (u,v,uv) has vertices 0,e1,e2,e1+e2+e3.
# An invertible linear map over Z/4 sends the last vertex to e3.
# Use the resulting two tetrahedra, with site number a+4*b.
G = 4**6
ALL = (1 << G) - 1
def vertex(a, j):
    return 0 if a == 0 else 4**(3*j+a-1)
site = [vertex(s%4,0) + vertex(s//4,1) for s in range(16)]
seed = [g for g in site for _ in range(2)]

@lru_cache(None)
def ops(g):
    out = []
    for j in range(6):
        a, s = (g >> (2*j)) & 3, 4**j
        if a:
            lo = (((1 << ((4-a)*s))-1) *
                  (ALL // ((1 << (4*s))-1)))
            out.append((lo, ALL ^ lo, a*s, (4-a)*s))
    return out

def shift(bits, g):
    for lo, hi, f, b in ops(g):
        bits = ((bits & lo) << f) | ((bits & hi) >> b)
    return bits

def plus(g, h):
    return sum(((((g >> (2*j)) & 3) + ((h >> (2*j)) & 3)) % 4) << (2*j)
               for j in range(6))

def layers(indices):
    d = [1] + [0]*len(indices)
    for i, u in enumerate(indices):
        for k in range(i+1, 0, -1):
            d[k] |= shift(d[k-1], seed[u])
    return d

def basis(rows):
    piv = {}
    for w in rows:
        while w:
            p = w.bit_length()-1
            if p not in piv:
                piv[p] = w
                break
            w ^= piv[p]
    return piv

# For a fixed horizontal target y and t=28-j, all attainable t-term
# incidence vectors have the same dot product with affine height bits.
# Two interchangeable indexed selections with odd height difference
# certify BOTH even heights over y. Compute their difference-space rank.
for marks in [(0,1),(0,2),(0,10)]:
    U = [u for u in range(32) if u not in marks]
    at = [[u for u in U if u//2 == s] for s in range(16)]
    affine = [sum(1 << u for u in U)]
    affine += [sum(1 << u for u in U if (seed[u] >> (2*j)) & 1)
               for j in range(6)]
    fullrank = len(U) - len(basis(affine))
    pairs = [([v[0]], [v[1]]) for v in at if len(v) == 2]
    rectangles = []
    for a,c in combinations(range(4),2):
        for b,d in combinations(range(4),2):
            ss = [a+4*b,c+4*d,a+4*d,c+4*b]
            if all(at[s] for s in ss):
                z = [at[s][0] for s in ss]
                rectangles.append((z[:2],z[2:]))
    core = layers(U)
    switch = []
    for left,right in pairs+rectangles:
        w = sum(1 << u for u in left+right)
        for f in affine:
            assert (f&w).bit_count()%2 == 0
        g = h = 0
        for u,v in zip(left,right):
            g,h = plus(g,seed[u]),plus(h,seed[v])
        assert g == h
        rest = layers([u for u in U if not w >> u & 1])
        a = len(left)
        cover = [shift(rest[t-a],g) if 0 <= t-a < len(rest) else 0
                 for t in range(31)]
        switch.append((w,cover))
    assert len(basis(w for w,_ in switch)) == fullrank
    whole = []
    for t in range(31):
        whole.append(len(basis(w for w,c in switch if c[t] == ALL)))
    print("marks",marks,"kernel dimension",fullrank,"switches",len(switch))
    print("t with all 4096 horizontal targets:",[t for t in range(31) if core[t]==ALL])
    print("rank of switches usable on every target, t=8..22:",whole[8:23])
    # Complements in U give the same distribution at 30-t.
    for t in range(8,16):
        if core[t] != ALL:
            print(" t",t,"unreachable",G-core[t].bit_count())
            continue
        if whole[t] == fullrank:
            print(" t",t,"target ranks",{fullrank:G})
            continue
        # Classify targets by their available switches, starting with
        # globally usable ones and splitting classes only when needed.
        initial = basis(w for w,c in switch if c[t]==ALL)
        active = [(ALL,initial)]
        solved = 0
        for w,c in switch:
            if c[t] in (0,ALL):
                continue
            new = []
            for targets,piv in active:
                v = w
                while v and v.bit_length()-1 in piv:
                    v ^= piv[v.bit_length()-1]
                yes = targets & c[t]
                if not v or not yes:
                    new.append((targets,piv))
                    continue
                if targets != yes:
                    new.append((targets ^ yes,piv))
                if len(piv)+1 == fullrank:
                    solved += yes.bit_count()
                else:
                    p2 = piv.copy()
                    p2[v.bit_length()-1] = v
                    new.append((yes,p2))
            active = new
            if not active:
                break
        ranks = Counter()
        if solved:
            ranks[fullrank] = solved
        for targets,piv in active:
            ranks[len(piv)] += targets.bit_count()
        assert sum(ranks.values()) == G
        print(" t",t,"target ranks",dict(sorted(ranks.items())))
```
