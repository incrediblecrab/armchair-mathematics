```python
from pathlib import Path
import tempfile, sys

work = Path(tempfile.mkdtemp(prefix="seven_omissions_"))
src = r'''
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from math import gcd, lcm, prod
import pickle, time

def templates():
    for b in (1, 2, 3):
        for m, f in [(1, 0)] + [(m, f) for m in range(2, 7)
                                  for f in range(1, 7//m + 1)]:
            rem = 7-m*f
            for runs in combinations_with_replacement(range(1, rem+1), b):
                if sum(runs) == rem and (not f or max(runs) < m):
                    yield m, f, tuple(reversed(runs))

def root(t):
    m, f, runs = t
    lengths = (m,)*f + runs
    k = len(lengths)-1 + int(f == 0)
    F = []
    for i, length in enumerate(lengths):
        for j in range(length):
            a = [0]*k
            if not f:
                a[0] = j
            if i:
                a[i-1+int(not f)] = 1
            F.append((j % m, *a))
    return m, tuple(F)

def formsums(F, labels, m):
    return [tuple([sum(F[i][0] for i in I) % m] +
                  [sum(F[i][j] for i in I) for j in range(1, len(F[0]))])
            for I in labels]

def comparisons(m, F, degree):
    labels = list(combinations_with_replacement(range(7), degree))
    S = formsums(F, labels, m)
    pairs, seen = [], set()
    for i, j in combinations(range(len(S)), 2):
        a = tuple(x-y for x, y in zip(S[i][1:], S[j][1:]))
        s = next((1 if x > 0 else -1 for x in a if x), 0)
        if not s:
            continue
        key = ((s*(S[i][0]-S[j][0])) % m, *(s*x for x in a))
        if key not in seen:
            seen.add(key)
            pairs.append((i, j))
    return labels, pairs

@lru_cache(maxsize=32768)
def roots(m, c, a):
    g = gcd(*a)
    if not g:
        return ()
    s = next(1 if z > 0 else -1 for z in a if z)
    e = tuple(s*z//g for z in a)
    den = m*g
    ans = []
    for i in range(g):
        num = (m*i-s*c) % den
        d = gcd(num, den)
        ans.append((e, num//d, den//d))
    return tuple(ans)

def bez(a, b):
    x, y, p, q, r, s = abs(a), abs(b), 1, 0, 0, 1
    while y:
        h = x//y
        x, y, p, q, r, s = y, x-h*y, q, p-h*q, s, r-h*s
    return x, p if a >= 0 else -p, r if b >= 0 else -r

@lru_cache(None)
def basis(e):
    k = len(e)
    C = [tuple(int(i == j) for i in range(k)) for j in range(k)]
    w = list(e)
    for j in range(1, k):
        a, b = w[0], w[j]
        if b:
            g, u, v = bez(a, b)
            A, B = C[0], C[j]
            C[0] = tuple(u*x+v*y for x,y in zip(A,B))
            C[j] = tuple((-b//g)*x+(a//g)*y for x,y in zip(A,B))
            w[0], w[j] = g, 0
    if w[0] == -1:
        C[0] = tuple(-x for x in C[0])
    assert tuple(sum(x*y for x,y in zip(e,col)) for col in C) == (1,)+(0,)*(k-1)
    return C

def restrict(m, F, key):
    e, num, den = key
    M = lcm(m, den)
    C = basis(e)
    G = []
    for c, *a in F:
        z = [sum(x*y for x,y in zip(a,col)) for col in C]
        G.append(((c*(M//m) + z[0]*num*(M//den)) % M, *z[1:]))
    d = gcd(M, *(a[0] for a in G))
    return M//d, tuple((a[0]//d, *a[1:]) for a in G)

def children(m, F, labels, pairs, last):
    S = formsums(F, labels, m)
    first = {}
    for idx, (i,j) in enumerate(pairs):
        a = tuple(x-y for x,y in zip(S[i][1:],S[j][1:]))
        c = (S[i][0]-S[j][0]) % m
        for key in roots(m,c,a):
            first.setdefault(key,idx)
    # The least newly vanishing comparison uniquely selects the next
    # codimension-one component on the greedy path to any given flat.
    for key, idx in first.items():
        if idx > last:
            yield (*restrict(m,F,key), idx)

def model(m, F):
    # Mixed radix embeds the generic stratum's triple-sum signature in
    # a finite cyclic group. The modulus is derived, not a search cap.
    z = [0]*7
    stride = 1
    for v in list(zip(*F))[1:]:
        lo, hi = min(v), max(v)
        z = [x+(y-lo)*stride for x,y in zip(z,v)]
        stride *= 1+3*(hi-lo)
    n = m*stride
    D = [(x+a[0]*stride) % n for x,a in zip(z,F)]
    o = D[0]
    D = [(x-o) % n for x in D]
    d = gcd(n,*D)
    return n//d, tuple(x//d for x in D)

def canon(n, D):
    A = sorted(D)
    g = [y-x for x,y in zip(A,A[1:])] + [A[0]+n-A[-1]]
    s = min(h[i:]+h[:i] for h in (g,g[::-1]) for i in range(7))
    P = [0]
    for x in s[:-1]:
        P.append(P[-1]+x)
    return tuple(P)

def pools(n,D):
    V = sorted({(x-y)%n for x in D for y in D})
    ix = {x:i for i,x in enumerate(V)}
    dif = [[ix[(x-y)%n] for x in D] for y in D]
    # hits[x] records which of the seven hosts through zero contain x.
    hits = [0]*len(V)
    for i,row in enumerate(dif):
        for j in row:
            hits[j] |= 1<<i
    pairhits = [h for x,h in zip(V,hits) if x and h.bit_count() >= 3]
    H = {a&b for a,b in combinations(pairhits,2) if (a&b).bit_count() >= 3}
    if not H:
        return V, {}
    # W[s] is the set of shifts whose host contains labeled subset s of D.
    pt = [sum(1<<dif[j][i] for j in range(7)) for i in range(7)]
    W = [(1<<len(V))-1]*128
    E = [0]
    for s in range(1,128):
        b = s & -s
        W[s] = W[s^b] & pt[b.bit_length()-1]
        if W[s].bit_count() >= 3:
            E.append(s)
    H = [h for h in H if 8+h.bit_count()*(len(E)-8) > 128]
    if not H:
        return V, {}
    translated = []
    for row in dif:
        Z = [0]*128
        for s in E[1:]:
            b = s & -s
            Z[s] = Z[s^b] | (1<<row[b.bit_length()-1])
        translated.append({Z[s] for s in E})
    kept = {}
    for h in H:
        P = set().union(*(translated[i] for i in range(7) if h>>i & 1))
        if len(P) > 128:
            kept[h] = P
    return V, kept

@lru_cache(maxsize=65536)
def poolmax(n,D):
    return max(map(len,pools(n,D)[1].values()),default=0)

def scan(t, outdir):
    m0,F0 = root(t)
    labels,pairs = comparisons(m0,F0,2)
    stats, survive = Counter(), []
    start = time.monotonic()
    def visit(m,F,last):
        k = len(F[0])-1
        n,D = model(m,F)
        if len(set(D)) != 7:
            return
        h = D[1]-D[0]
        if sum((x+h)%n in D for x in D) != 7-len(t[2]):
            return
        stats[k,'valid'] += 1
        best = poolmax(n,canon(n,D))
        if best:
            stats[k,'survive'] += 1
            survive.append((m,F,best))
        if k:
            for M,G,i in children(m,F,labels,pairs,last):
                visit(M,G,i)
    visit(m0,F0,-1)
    tag = '_'.join(map(str,(t[0],t[1],*t[2])))
    with (outdir/('pairs_'+tag+'.pkl')).open('wb') as f:
        pickle.dump((t,stats,survive),f)
    print(t, 'strata/survivors by free dimension:',
          [(k,stats[k,'valid'],stats[k,'survive']) for k in range(len(F0[0]))],
          'largest surviving pool:',max((s[2] for s in survive),default=0),
          'seconds:',round(time.monotonic()-start,2),flush=True)
'''
(work / "seven.py").write_text(src)
sys.path.insert(0,str(work))
import seven
print("Work directory:", work, flush=True)
T = list(seven.templates())
print("Run templates by free dimension:",
      sorted(seven.Counter(len(seven.root(t)[1][0])-1 for t in T).items()))
assert seven.poolmax(8,tuple(range(7))) == 218
for t in T:
    if len(seven.root(t)[1][0])-1 <= 2:
        seven.scan(t,work)
```
