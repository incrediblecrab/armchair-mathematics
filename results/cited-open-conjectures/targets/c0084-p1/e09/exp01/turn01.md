```python
from functools import cache, lru_cache
from collections import Counter

# p(w)_i = <rho, w alpha_i^vee>; rho has all four simple pairings 1.
# Its stabilizer is trivial, so these integer tuples identify elements exactly.
P = [(1, 1, 1, 1)]
ids = {P[0]: 0}
L = [0]
right = [[-1]*4]
up_index = [set()]
def step(v, s):
    u = right[v][s]
    if u != -1:
        return u
    a,b,c,d = P[v]
    if s == 0: p = (-a,b+a,c+a,d+a)
    elif s == 1: p = (a+b,-b,c+b,d+b)
    elif s == 2: p = (a+c,b+c,-c,d)
    else: p = (a+d,b+d,c,-d)
    u = ids.get(p)
    if u is None:
        u = ids[p] = len(P)
        P.append(p)
        L.append(L[v] + (1 if P[v][s] > 0 else -1))
        right.append([-1]*4)
        up_index.append(set())
    right[v][s] = u
    right[u][s] = v
    return u

def elem(text):
    v = 0
    for ch in text:
        v = step(v, ord(ch)-97)
    return v

@cache
def last(v):
    return next(s for s in range(4) if P[v][s] < 0)

@cache
def word(v):
    if not v: return ""
    s = last(v)
    return word(step(v,s)) + chr(97+s)

def maximal(v):
    return P[v][2] < 0 and P[v][3] < 0

def le(x, y):
    if L[x] > L[y]: return False
    while x and y:
        s = last(y)
        y = step(y,s)
        if P[x][s] < 0:
            x = step(x,s)
        elif L[x] > L[y]:
            return False
    return not x

@cache
def down(v):
    if not v: return ()
    s = last(v)
    h = step(v,s)
    # Delete one position, including deletions giving a nonreduced expression.
    ans = (h,) + tuple(step(k,s) for k in down(h))
    assert len(set(ans)) == L[v] and all(L[k] < L[v] for k in ans)
    return ans

@lru_cache(maxsize=256)
def ideal(v):
    if not v: return frozenset([0])
    s = last(v)
    old = ideal(step(v,s))
    return old.union(step(k,s) for k in old if P[k][s] > 0)

indexed = set()
def graph(v):
    I = ideal(v)
    for k in I.difference(indexed):
        for h in down(k):
            up_index[h].add(k)
    indexed.update(I)
    return I

def degree(v,I):
    return L[v] + len(up_index[v] & I)

def eligible(x,I):
    return {k for k in up_index[x] & I if maximal(k)}

@cache
def upper(v):
    # Insert into ALL reduced expressions, by recursing on all right descents.
    ans = {step(v,s) for s in range(4) if P[v][s] > 0}
    for s in range(4):
        if P[v][s] < 0:
            ans.update(step(h,s) for h in upper(step(v,s)) if P[h][s] > 0)
    return frozenset(ans)

@cache
def mupper(v):
    # Multiplication by cd identifies the minimal and maximal quotient orders,
    # shifting every length by two. The quotient is graded by Coxeter length.
    m = step(step(v,3),2)
    return frozenset(step(step(h,2),3) for h in upper(m)
                     if P[h][2] > 0 and P[h][3] > 0)

def adjacent(v):
    return mupper(v) | {k for k in down(v) if L[k]+1 == L[v] and maximal(k)}

def ball(centers):
    acc = set(centers)
    for _ in range(2):
        acc.update(set().union(*(adjacent(v) for v in tuple(acc))))
    return acc

swaps = [str.maketrans("abcd", target) for target in ("abcd","bacd","abdc","badc")]
def orbit(v):
    return {elem(word(v).translate(tr)) for tr in swaps}

def fixed(v):
    return elem(word(v).translate(swaps[2])) == v

w = elem("abc"*4+"d")
x = elem("bcacd")
y = elem("cacbcacd")
I = graph(w)
E = eligible(x,I)
assert maximal(x) and maximal(w) and x in I
assert (degree(x,I), degree(y,I), {v for v in E if degree(v,I)>L[w]}) == (13,14,{y})
assert len(E) == 5
assert mupper(w) == {h for h in upper(w) if maximal(h)}
centers = orbit(w)
B = ball(centers)
print("center orbit:", sorted(word(v) for v in centers))
print("radius-two union:",len(B),"lengths:",sorted(Counter(L[v] for v in B).items()),
      "maximal comparable pairs:",sum(len(ideal(v))//4 for v in B), flush=True)

# Identify the single-witness seeds, but compute each diagram orbit only once.
def seedscan(t):
    if fixed(t): return []
    I = graph(t)
    Z = {v for v in I if maximal(v) and degree(v,I)>L[t]}
    seeds = []
    for h in I:
        if not maximal(h) or degree(h,I)!=L[t]: continue
        pos = eligible(h,I) & Z
        if len(pos)==1:
            k = next(iter(pos))
            if L[k]-L[h]==3:
                seeds.append((h,k))
    return seeds

base_tops = sorted({min(orbit(t),key=word) for t in B},key=lambda t:(L[t],word(t)))
base_pairs = [(t,h,k) for t in base_tops for h,k in seedscan(t)]
print("single-witness seeds in reconstructed ball: orbit representatives",len(base_pairs),
      "expanded",sum(len(orbit(t)) for t,h,k in base_pairs),
      "by top length",sorted(Counter(L[t] for t,h,k in base_pairs).items()),flush=True)
print("representative seed sample (w,x,y):",[(word(t),word(h),word(k)) for t,h,k in base_pairs[:8]])

# Precompute the already-investigated interior-d insertion family, up to the
# largest final length needed here, including its diagram images.
interior = set()
abc = "abc"
for n in range(4,max(map(lambda t:L[t], B))+3):
    for direction in (1,-1):
        p = "".join(abc[(2+(i-n+1)*direction)%3] for i in range(n))
        for cut in range(n):
            u = elem(p[:cut]+"d"+p[cut:]+"d")
            if L[u] == n+2:
                interior.update(orbit(u))

def search(t,h,r,known):
    I0 = graph(t)
    old = eligible(h,I0)
    watch = [h]+sorted(old,key=lambda v:-degree(v,I0))
    target = L[t]+r
    stat = Counter()
    samples = {}
    layer = {t}
    for j in range(1,r+1):
        layer = set().union(*(mupper(u) for u in layer)) if layer else set()
        keep = set()
        for u in sorted(layer,key=word):
            if j == r:
                stat["final reached"] += 1
                if u in known or u in interior or (L[u]<=22 and fixed(u)):
                    stat["known skipped"] += 1
                    continue
            I = graph(u)
            # d_u(v)>target iff A_u(v)>r-q_t(v); no intermediate equality test.
            if any(degree(v,I)>target for v in watch): continue
            if j<r:
                keep.add(u)
                continue
            assert all(degree(v,I)==target for v in watch)
            stat["old equalities"] += 1
            added = eligible(h,I)-old
            assert len(added)<=r
            positive_new = {v for v in added if degree(v,I)>target}
            # Independent of the neighbor test: scan the full interval [h,u].
            z = next((v for v in sorted(I,key=lambda v:(L[v],word(v)))
                      if le(h,v) and degree(v,I)>target),None)
            case = "replacement witness" if positive_new else "regular" if z is None else "HIT"
            assert not positive_new or z is not None
            stat[case] += 1
            if case not in samples:
                samples[case] = (word(u),word(h),degree(h,I),
                    None if z is None else (word(z),degree(z,I)),
                    sorted((word(v),degree(v,I)) for v in old|added))
            if case == "HIT":
                print("COUNTEREXAMPLE (U,x,d(x),z and degree,all eligible and degrees)",
                      samples[case],flush=True)
                return stat,samples
        if j<r:
            stat["intermediate kept at gain "+str(j)] += len(keep)
            layer = keep
    return stat,samples

# First take the fully specified logarithmic near miss beyond radius two.
st,ex = search(w,x,3,B)
print("explicit seed, gain 3:",dict(st))
print("exact sample per outcome (U,x,d(x),z and degree,all eligible and degrees):",ex,flush=True)
```
