```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product

# Simple-coroot coordinates, alpha_1 short. Each affine element is (p,q,u)=t_(p,q) u.
def mm(A, B):
    a,b,c,d = A
    e,f,g,h = B
    return (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)

def mv(A, p, q):
    a,b,c,d = A
    return a*p+b*q, c*p+d*q

Id = (1,0,0,1)
S1, S2, St = (-1,1,0,1), (1,0,3,-1), (1,-1,0,-1)
F = [Id]
for A in F:
    for s in (S1,S2):
        B = mm(A,s)
        if B not in F:
            F.append(B)
assert len(F) == 12
mul = [[F.index(mm(A,B)) for B in F] for A in F]
gen = [F.index(A) for A in (St,S1,S2)]
directions = {}
for i,A in enumerate(F):
    inv = mul[i].index(0)
    for j,v in ((1,(1,0)),(2,(0,1))):
        d = mv(A,*v)
        if d < (0,0):
            d = (-d[0],-d[1])
        r = mul[mul[i][gen[j]]][inv]
        assert directions.get(d,r) == r
        directions[d] = r
assert len(directions) == len(set(directions.values())) == 6

# s0=t_(1,2) s_theta with theta=3 alpha_1+2 alpha_2.
dr = [mv(A,1,2) for A in F]
def right(g,j):
    p,q,u = g
    if j == 0:
        dp,dq = dr[u]
        p,q = p+dp,q+dq
    return p,q,mul[u][gen[j]]

# All desired lengths <= 6+sum_{positive roots} <root,lambda> <=54.
N = 54
G, ix, words, parents, R = [(0,0,0)], {(0,0,0):0}, [b''], [-1], []
for g in G:
    i = ix[g]
    if len(words[i]) == N+1:
        R.append(None)
        continue
    row = []
    for j in range(3):
        v = right(g,j)
        if v not in ix:
            ix[v] = len(G)
            G.append(v)
            words.append(words[i]+bytes([j]))
            parents.append(i)
        row.append(ix[v])
    R.append(row)
L = list(map(len,words))
def word(i):
    return ''.join(map(str,words[i])) or 'e'

@cache
def down(i):
    if i == 0:
        return ()
    p,j = parents[i],words[i][-1]
    # All one-letter deletions, including those with nonreduced products.
    ds = (p,) + tuple(R[v][j] for v in down(p))
    assert len(set(ds)) == L[i] and all(L[v]<L[i] for v in ds)
    return ds

def ideal(i):
    I = {0}
    for j in words[i]:
        I |= {R[v][j] for v in I}
    return I

def embedding(x,y):
    # Right-to-left subword test. Return 1-based positions for an actual reduced subword.
    if L[x] > L[y]:
        return None
    positions = []
    for k in range(L[y]-1,-1,-1):
        v = R[x][words[y][k]]
        if L[v] < L[x]:
            x = v
            positions.append(k+1)
    return tuple(reversed(positions)) if x == 0 else None

@cache
def dominant(p,q):
    return next((P,Q) for A in F for P,Q in [mv(A,p,q)]
                if 2*P-Q >= 0 and -3*P+2*Q >= 0)

def desc12(i):
    return all(L[R[i][j]] < L[i] for j in (1,2))

totals = defaultdict(Counter)
hists = defaultdict(Counter)
matched = defaultdict(Counter)
examples = {}
failures = []
def examine(a,b,k,w):
    I = ideal(w)
    maxes = {G[i][:2]:i for i in I if desc12(i)}
    assert len(I) == 12*len(maxes) and all(G[i][:2] in maxes for i in I)
    if k == 0:
        p0,q0 = 2*a+b,3*a+2*b
        # Independently enumerate the dominant points below lambda, then their finite orbits.
        expected = set()
        for p in range(p0+1):
            for q in range(q0+1):
                if 2*p-q >= 0 and -3*p+2*q >= 0:
                    expected.update(mv(A,p,q) for A in F)
        assert set(maxes) == expected

    # Independent full-interval check: every edge is counted at its longer endpoint.
    degree = {i:L[i] for i in I}
    maximal_up = defaultdict(set)
    for y in I:
        for x in down(y):
            degree[x] += 1
            if desc12(x) and desc12(y):
                maximal_up[x].add(y)

    lines = defaultdict(list)
    for dp,dq in directions:
        for p,q in maxes:
            lines[dp,dq,dq*p-dp*q].append((p,q))
    def destinations(p,q):
        for (dp,dq),r in directions.items():
            for e in lines[dp,dq,dq*p-dp*q]:
                if e != (p,q):
                    yield e,r

    deg = {e:6+sum(1 for _ in destinations(*e)) for e in maxes}
    assert all(degree[i] == deg[G[i][:2]] >= L[w] for i in I)
    pos = sorted((i for e,i in maxes.items() if deg[e]>L[w]),key=lambda i:(L[i],i))
    stats = Counter(tops=1, pairs=len(maxes), positive=len(pos))
    records = {}
    for e,x in maxes.items():
        if deg[e] != L[w]:
            continue
        stats['zero'] += 1
        up,unfiltered = [],[]
        for f,r in destinations(*e):
            y = ix[(*f,mul[r][G[x][2]])]
            assert y in I
            if L[y] > L[x]:
                if deg[f] > L[w]:
                    unfiltered.append(y)
                if y == maxes[f]:
                    up.append(y)
        assert set(up) == maximal_up[x]
        detectors = [y for y in up if degree[y]>L[w]]
        z = next((y for y in pos if embedding(x,y) is not None), None)
        assert not detectors or z is not None
        records[e] = (z is not None,len(detectors))
        if z is None:
            continue
        stats['decisive'] += 1
        hists[k][len(detectors)] += 1
        stats['lost_to_maximality'] += int(len(unfiltered)>len(detectors))
        stats['has_cover_detector'] += int(any(L[y]==L[x]+1 for y in detectors))
        certificate = dict(ab=(a,b),cut=k,w=word(w),L=L[w],size=len(I),
                           x=(word(x),e,degree[x]),
                           z=(word(z),G[z][:2],degree[z]),
                           x_in_z=embedding(x,z),z_in_w=embedding(z,w),
                           full_positive_up=len(unfiltered),
                           eligible_up=[(word(y),degree[y]) for y in sorted(up)])
        if not detectors:
            stats['failures'] += 1
            if len(failures)<3:
                failures.append(certificate)
        score = (len(detectors),-(len(unfiltered)-len(detectors)),L[w],L[x])
        if k not in examples or score < examples[k][0]:
            examples[k] = (score,certificate)
    totals[k].update(stats)
    return records

for a,b in product(range(4),repeat=2):
    if a+b == 0:
        continue
    p,q = 2*a+b,3*a+2*b
    orbit = {mv(A,p,q) for A in F}
    double = [ix[(*e,u)] for e in orbit for u in range(12)]
    h = max(double,key=L.__getitem__)
    assert sum(L[i]==L[h] for i in double)==1 and L[h]==6+10*a+6*b and desc12(h)
    base = examine(a,b,0,h)
    for j in (1,2):
        P,Q = mv(F[gen[j]],*G[h][:2])
        w = ix[P,Q,mul[gen[j]][G[h][2]]]
        assert L[w] == L[h]-1
        if not desc12(w):
            totals[j]['skipped_nonmax'] += 1
            continue
        cut = examine(a,b,j,w)
        for e in base.keys() & cut.keys():
            dw0,n0 = base[e]
            dw1,n1 = cut[e]
            matched[j]['zero_in_both'] += 1
            matched[j][('decisive_status',dw0,dw1)] += 1
            if dw0 and dw1:
                matched[j][('survivors_before_after',n0,n1)] += 1

print("directions in simple-coroot coordinates:",sorted(directions))
for k in range(3):
    print("cut",k,"totals",dict(totals[k]),"detector histogram",dict(sorted(hists[k].items())))
    if k:
        print("matched zero starts",dict(matched[k]))
    if k in examples:
        print("tight example:",examples[k][1])
print("counterexamples:",failures)
```
