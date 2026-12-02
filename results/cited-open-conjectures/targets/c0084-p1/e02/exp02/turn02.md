```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import gcd

# Independent full-alcove computation. h=(a,b,c,d,e,f) acts by
# (x,y) -> (a+c*x+d*y, b+e*x+f*y), in simple coroot coordinates, alpha_1 short.
E = (0,0,1,0,0,1)
def right(h, s):
    a,b,c,d,e,f = h
    if s == 0:
        return (a+c+2*d, b+e+2*f, c,-c-d,e,-e-f)
    if s == 1:
        return (a,b,-c,c+d,-e,e+f)
    return (a,b,c+3*d,-d,e+3*f,-f)

# Every requested coset lies in the length-38 ball: 32+ell(w_J)=38.
G, words, index = [E], [()], {E:0}
for i,h in enumerate(G):
    if len(words[i]) == 38:
        break
    for s in range(3):
        v = right(h,s)
        if v not in index:
            index[v] = len(G)
            G.append(v)
            words.append(words[i]+(s,))
ell = list(map(len,words))
cosmax = {}
for i,h in enumerate(G):
    if all((j := index.get(right(h,s))) is not None and ell[j] < ell[i]
           for s in (1,2)):
        assert h[:2] not in cosmax
        cosmax[h[:2]] = i

tops = []
for p in product(range(-4,5), repeat=2):
    t = index.get(p+E[2:])
    if t is not None and ell[t] <= 32:
        tops.append(cosmax[p])
tops.sort(key=lambda i: (ell[i],G[i][:2]))

@cache
def evaluate(w):
    if not w:
        return 0
    return index[right(G[evaluate(w[:-1])],w[-1])]

# Strong exchange supplies every downward neighbor, even for nonreduced deletions.
down, ideal = [], []
for i,w in enumerate(words):
    if ell[i] > max(ell[t] for t in tops):
        break
    edges = [(evaluate(w[:j]+w[j+1:]), int(s != 1)) for j,s in enumerate(w)]
    assert len({y for y,_ in edges}) == ell[i] and all(ell[y]<ell[i] for y,_ in edges)
    down.append(edges)
    mask = 1 << i
    for y,_ in edges:
        mask |= ideal[y]
    ideal.append(mask)

def members(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def subwords(w):
    found = {0}
    for s in w:
        found |= {index[right(G[i],s)] for i in found}
    return found

# coroot direction -> (finite root type: 0 short/1 long, root functional)
roots = {(1,0):(0,2,-1), (1,3):(0,-1,1), (2,3):(0,1,0),
         (0,1):(1,-3,2), (1,1):(1,3,-1), (1,2):(1,0,1)}

stats, samples, increases, hits = Counter(), [], [], []
for W in tops:
    L, lam = ell[W], G[W][:2]
    A = set(members(ideal[W]))
    assert A == subwords(words[W])
    P = {G[i][:2] for i in A}
    assert len(A) == 12*len(P) and all(cosmax[p] in A for p in P)

    deg = {i:[0,0] for i in A}
    up = defaultdict(set)
    for z in A:
        for y,kind in down[z]:
            deg[z][kind] += 1
            deg[y][kind] += 1
            up[y].add(z)
    assert all(deg[i] == deg[cosmax[G[i][:2]]] for i in A)
    q = {i:sum(deg[i])-L for i in A}
    pos_ideal = 0
    for z in A:
        if q[z] > 0:
            pos_ideal |= ideal[z]

    stats['tops'] += 1
    stats['full_elements_summed_over_tops'] += len(A)
    stats['maximal_pairs'] += len(P)
    stats['tops_with_positive'] += bool(pos_ideal)
    for mu in P:
        X = cosmax[mu]
        a,b,c,d,e,f = G[X]
        predicted_up = set()
        split = [3,3]
        for p in P-{mu}:
            dx,dy = p[0]-a,p[1]-b
            k = gcd(dx,dy)
            if dx<0 or (dx==0 and dy<0):
                k = -k
            u,v = dx//k,dy//k
            if (u,v) not in roots:
                continue
            kind,r,s = roots[u,v]
            split[kind] += 1
            # Actual reflected alcove has finite part (I - coroot * root) g_mu.
            h1,h2 = r*c+s*e,r*d+s*f
            Y = index[p+(c-u*h1,d-u*h2,e-v*h1,f-v*h2)]
            assert Y in A
            if ell[Y] > ell[X]:
                predicted_up.add(Y)
        assert split == deg[X] and predicted_up == up[X]
        elig = sorted(Y for Y in up[X] if Y == cosmax[G[Y][:2]])
        lost = sorted(up[X]-set(elig))
        n_good = sum(q[Y]>0 for Y in elig)
        for Y in elig:
            if q[Y] > q[X]:
                increases.append((q[X],L,lam,mu,G[Y][:2],q[Y]))
        if q[X] != 0:
            continue
        stats['zero_sources'] += 1
        stats['zero_sources_in_irregular_tops'] += bool(pos_ideal)
        stats['zero_sources_with_ineligible_upward_edge'] += bool(lost)
        stats['eligible_upward_edges_from_zero'] += len(elig)
        stats['ineligible_upward_edges_from_zero'] += len(lost)
        has_positive_above = bool((1 << X) & pos_ideal)
        stats['zero_with_positive_above_full_subword_order'] += has_positive_above
        stats['zero_with_positive_eligible'] += bool(n_good)
        if has_positive_above and not n_good:
            z = min((z for z in A if q[z]>0 and (ideal[z]>>X)&1),key=lambda j:(ell[j],j))
            hits.append((lam,mu,G[z][:2],words[W],words[X],words[z],deg[X],deg[z],
                         [(G[y][:2],ell[y],deg[y]) for y in elig]))
        if pos_ideal and elig and lost:
            def row(y):
                return (G[y][:2],ell[y],tuple(deg[y]),q[y])
            samples.append(((L,len(elig)+len(lost),lam,mu), words[W],words[X],
                            row(X),list(map(row,elig)),list(map(row,lost)),
                            min((row(cosmax[p]) for p in P if q[cosmax[p]]>0),
                                key=lambda v:(v[1],v[0]))))

print("Full-group audit:", dict(stats))
print("Counterexamples:", len(hits), hits[:1])
print("Eligible increases (including positive sources):",len(increases),
      "smallest (source defect, top length, lambda, mu, endpoint, target defect):",
      min(increases,default=None))
if samples:
    key,ww,wx,x,eligible,lost,pos = min(samples)
    print("Zero source in irregular top: (L, number upward, lambda, mu)",key)
    print("Reduced words w,x:", ''.join(map(str,ww)), ''.join(map(str,wx)))
    print("Rows: lattice point, actual length, (short,long incl. 3 internal each), defect")
    print("x:",x, "all eligible upward:",eligible,"all ineligible upward:",lost)
    print("Positive maximum in I_w (not necessarily above x):",pos)
```
