```python
from collections import Counter, defaultdict
from itertools import combinations_with_replacement
from math import gcd

def classify(h):
    # A label (i,c) denotes i*b+c mod q for blocks, or 2*i*a+c mod 2q
    # for parity. Record exactly which pairs of labeled triple sums agree.
    parity = h == 0
    labels = ([(0,c) for c in (0,2,4,6)] + [(i,1) for i in range(3)]
              if parity else [(0,c) for c in range(4)] + [(1,c) for c in range(h)])
    tri = {(sum(i for i,c in t), sum(c for i,c in t))
           for t in combinations_with_replacement(labels, 3)}
    R = set()
    for i,c in tri:
        for j,e in tri:
            u, v = i-j, c-e
            if (u,v) <= (0,0) or (parity and v % 2):
                continue
            R.add((u, v//2 if parity else v))
    R = sorted(R)
    M = max(max(abs(v) for u,v in R),
            max(abs(u*y-v*x) for u,v in R for x,y in R))

    # If two relations hold, q divides their determinant. For q>M all
    # active relations therefore lie on one nonvertical rational line.
    # Along a primitive direction (u,v), precisely the multiples of
    # ord_q(u*b+v) vanish. This lists every possible large-q signature.
    lines = defaultdict(list)
    for u,v in R:
        if u:
            g = gcd(u, abs(v))
            lines[u//g,v//g].append((g,(u,v)))
    templates = {()}
    for line in lines.values():
        for d in range(1, max(g for g,r in line)+1):
            templates.add(tuple(sorted(r for g,r in line if g % d == 0)))

    reps = {}
    start = 4 if parity else len(labels)
    for q in range(start, max(360, M+1)+1):
        for b in range(q):
            sig = tuple((u,v) for u,v in R if (u*b+v) % q == 0)
            if sig not in reps:
                n = 2*q if parity else q
                D = tuple(sorted({((2 if parity else 1)*i*b+c) % n
                                  for i,c in labels}))
                reps[sig] = (q,b,n,D)
        if q >= M and templates.issubset(reps):
            break
    missing = len(templates - reps.keys())
    print("class", h or "parity", "relations",len(R),"determinant cutoff",M,
          "last modulus q",q,"large-q templates",len(templates),
          "missing templates",missing,"all signatures",len(reps),flush=True)
    assert q >= M and not missing
    return [rep for rep in reps.values() if len(rep[3]) == len(labels)]

def submasks(t):
    x = t
    while True:
        yield x
        if not x:
            return
        x = (x-1) & t

def certify(n, D):
    cap = 1 << len(D)
    ts = [sum(1 << ((d+t)%n) for d in D) for t in range(n)]
    point = [sum(1 << ((z-d)%n) for d in D) for z in range(n)]
    support = {0:(1<<n)-1}
    # For a nonempty largest anchor X inside D, any Y compatible with
    # X lies in a translate meeting D. Compute the FULL support of each Y.
    for t in {(x-y)%n for x in D for y in D}:
        for y in reversed(list(submasks(ts[t]))):
            if y not in support:
                p = y & -y
                support[y] = support[y^p] & point[p.bit_length()-1]
    bins = Counter((y.bit_count(),s) for y,s in support.items() if s.bit_count() >= 2)
    anchors = {(x.bit_count(),support[x]) for x in submasks(ts[0])
               if x and support[x].bit_count() >= 2}
    method = "count"
    for r,a in sorted(anchors):
        pool = [(s,w) for (j,s),w in bins.items() if j <= r and s & a]
        if sum(w for s,w in pool) <= cap:
            continue
        method = "color"
        colors = []
        for s,w in sorted(pool,key=lambda p:(-p[0].bit_count(),-p[1],p[0])):
            for i,u in enumerate(colors):
                if not s & u:
                    colors[i] |= s
                    w -= 1
                    if not w:
                        break
            colors.extend([s]*w)
            if len(colors) > cap:
                return "unresolved"
    return method

# Why a signature transfers the maximum: normalize a nonempty hole to
# contain 0. Every hole is now in the union of the powersets of D-d.
# Its coordinates are labeled d_i-d_j. A common shift of D covering
# specified coordinates exists iff one can choose a d_k for each such
# coordinate so all d_i-d_j-d_k agree. Each equality is a triple-sum
# equality. Coordinate identifications are also determined (pad by 0).
for h in (3,2,0):
    reps = classify(h)
    tally = Counter()
    unresolved = []
    for q,b,n,D in reps:
        method = certify(n,D)
        tally[method] += 1
        if method == "unresolved":
            unresolved.append((q,b))
    print("class", h or "parity", "full-cardinality signature certificates",
          dict(tally), "unresolved (q,b)",unresolved,flush=True)
```
