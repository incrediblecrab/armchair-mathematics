```python
from collections import Counter, defaultdict
from functools import cache

# Coordinates are in the simple coroot basis; alpha_1 is short.
I = (1, 0, 0, 1)
roots = ((2,-1), (-3,2), (-1,1), (1,0), (3,-1), (0,1))
dirs = ((1,0), (0,1), (1,3), (2,3), (1,1), (1,2))

def mul(A, B):
    a,b,c,d = A
    e,f,g,h = B
    return (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)

def act(A, p):
    a,b,c,d = A
    x,y = p
    return (a*x+b*y, c*x+d*y)

def refl(r, u):
    a,b = r
    x,y = u
    assert a*x+b*y == 2
    return (1-x*a, -x*b, -y*a, 1-y*b)

R = tuple(refl(r,u) for r,u in zip(roots,dirs))
S = (R[5], R[0], R[1])
def step(k, p):
    x,y = act(S[k], p)
    return (x+1,y+2) if k == 0 else (x,y)

F = [I]
for v in F:
    for s in S[1:]:
        g = mul(s,v)
        if g not in F:
            F.append(g)
assert len(F) == 12
inv = {v: next(g for g in F if mul(v,g)==I) for v in F}
neg = {}
for v in F:
    a,b,c,d = v
    rows = [(h*a+k*c,h*b+k*d) for h,k in roots]
    assert all(r in roots or (-r[0],-r[1]) in roots for r in rows)
    neg[v] = tuple(int(r not in roots) for r in rows)

@cache
def length(p, v):
    x,y = p
    return sum(abs(a*x+b*y-e) for (a,b),e in zip(roots,neg[v]))

def bits(B):
    while B:
        t = B & -B
        yield t.bit_length()-1
        B ^= t

# BFS gives reduced words for the minimal lifts; append 121212 for maxima.
P = [(0,0)]
idx = {P[0]:0}
word = [""]
parent = [None]
for i,p in enumerate(P):
    if len(word[i]) == 60-6:
        continue
    for k in range(3):
        q = step(k,p)
        if q not in idx:
            idx[q] = len(P)
            P.append(q)
            word.append(str(k)+word[i])
            parent.append((k,i))

V, L, down, spherical = [], [], [], []
for i,p in enumerate(P):
    lens = {v:length(p,v) for v in F}
    n = len(word[i])
    assert min(lens.values()) == n and max(lens.values()) == n+6
    v, = [v for v in F if lens[v]==n+6]
    V.append(v)
    L.append(n+6)
    spherical.append(all(length(step(k,p),mul(S[k],v)) < L[i] for k in (1,2)))
    if i == 0:
        D = 1
    else:
        k,h = parent[i]
        D = down[h]
        for j in bits(down[h]):
            D |= 1 << idx[step(k,P[j])]
    down.append(D)
    assert D & (1<<i) and all(j==i or L[j]<L[i] for j in bits(D))

N = len(P)
above = [0]*N
for j,D in enumerate(down):
    for i in bits(D):
        above[i] |= 1<<j

lines = [defaultdict(int) for _ in dirs]
def linekey(p,u):
    return u[0]*p[1]-u[1]*p[0]
for i,p in enumerate(P):
    for k,u in enumerate(dirs):
        lines[k][linekey(p,u)] |= 1<<i
strings = [tuple(lines[k][linekey(p,u)] for k,u in enumerate(dirs)) for p in P]

up, cover, discarded = [0]*N, [0]*N, [0]*N
for i,p in enumerate(P):
    for k,B in enumerate(strings[i]):
        f = mul(R[k],V[i])
        for j in bits(B ^ (1<<i)):
            h = length(P[j],f)
            if h > L[i]:
                assert above[i] & (1<<j)
                if f == V[j]:
                    up[i] |= 1<<j
                    if h == L[i]+1:
                        cover[i] |= 1<<j
                else:
                    discarded[i] |= 1<<j

def counts(w,i):
    return tuple((down[w]&B).bit_count() for B in strings[i])

stats = Counter()
hist = Counter()
failure = example = score = None
previous = 0
for bound in (24,40,60):
    for w in range(N):
        if not previous < L[w] <= bound:
            continue
        stats["all_max_tops"] += 1
        if spherical[w]:
            stats["excluded_double_max"] += 1
            continue
        stats["tested_tops"] += 1
        D = down[w]
        positive = below_positive = 0
        for j in bits(D):
            d = sum(counts(w,j))
            assert d >= L[w] and (j!=w or d==L[w])
            if d > L[w]:
                positive |= 1<<j
                below_positive |= down[j]
        zeros = D & ~positive
        need = zeros & below_positive
        stats["endpoint_pairs"] += D.bit_count()
        stats["zero_bottoms"] += zeros.bit_count()
        stats["zero_with_positive_above"] += need.bit_count()
        for i in bits(need):
            hits = up[i] & positive
            hidden = discarded[i] & positive
            number = hits.bit_count()
            hist[number] += 1
            stats["with_discarded_positive_up_image"] += bool(hidden)
            stats["detected_only_by_long_edges"] += bool(hits) and not bool(hits & cover[i])
            if not hits:
                stats["failures"] += 1
                if failure is None:
                    failure = (w,i,positive)
            elif failure is None:
                rank = (bool(hidden) and number==1, not bool(hits & cover[i]),
                        bool(hidden), number==1, -L[w], -(up[i]&D).bit_count())
                if score is None or rank > score:
                    score, example = rank, (w,i,positive)
    print("CUMULATIVE",bound,dict(stats),"failures",stats["failures"],
          "histogram_positive_literal_neighbors",dict(sorted(hist.items())),flush=True)
    previous = bound

case = failure or example
if case is not None:
    w,i,positive = case
    print("COUNTEREXAMPLE" if failure else "DETECTION EXAMPLE")
    candidates = positive & above[i]
    witness = next(bits((candidates & discarded[i]) or (candidates & ~up[i]) or candidates))
    print("direction order",dirs)
    print("top",P[w],"finite matrix",V[w],"length",L[w],"word",word[w]+"121212")

    # Independent audit: enumerate individual affine group elements by subwords.
    Q = {((0,0),I)}
    for ch in reversed(word[w]+"121212"):
        k = int(ch)
        Q |= {(step(k,p),mul(S[k],v)) for p,v in Q}
    assert len(Q)==12*down[w].bit_count()
    assert {idx[p] for p,v in Q}==set(bits(down[w]))

    def audit(h):
        p,v = P[h],V[h]
        tally = [0]*6
        actual = set()
        for q,f in Q:
            A = mul(f,inv[v])
            a,b,c,d = A
            if a*d-b*c != -1:
                continue
            x,y = act(A,p)
            shift = (q[0]-x,q[1]-y)
            if act(A,shift) != (-shift[0],-shift[1]):
                continue
            tally[R.index(A)] += 1
            j = idx[q]
            if f==V[j] and L[j]>L[h]:
                actual.add(j)
        assert tuple(tally)==counts(w,h) and actual==set(bits(up[h]&down[w]))
        return tuple(tally)

    for label,h in [("bottom",i),("independent witness",witness)]+[
            ("literal maximal upward neighbor",j) for j in bits(up[i]&down[w])]:
        c = audit(h)
        print(label,"point",P[h],"finite matrix",V[h],"length",L[h],
              "word",word[h]+"121212","strings",c,"degree",sum(c),"defect",sum(c)-L[w])
    for k,B in enumerate(strings[i]):
        if B & (1<<witness) and discarded[i] & (1<<witness):
            f = mul(R[k],V[i])
            a,b = roots[k]
            u = dirs[k]
            t = ((P[witness][0]-P[i][0])//u[0] if u[0]
                 else (P[witness][1]-P[i][1])//u[1])
            print("discarded actual image at witness point: direction",u,
                  "affine level",a*P[i][0]+b*P[i][1]+t,
                  "finite matrix",f,"length",length(P[witness],f))
    print("full subword ideal size",len(Q),"audited")
```
