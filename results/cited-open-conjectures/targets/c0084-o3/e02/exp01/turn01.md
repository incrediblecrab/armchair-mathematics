```python
from collections import Counter, deque
from functools import cache

# Affine maps in coordinates (<alpha_short,p>, <alpha_long,p>).
# (A,B,C,D,h,k) sends (p,q) to (Ap+Bq+h,Cp+Dq+k).
E = (1, 0, 0, 1, 0, 0)
S = ((1, 0, -3, -1, 0, 1), (-1, 0, 3, 1, 0, 0), (1, 1, 0, -1, 0, 0))

def mul(g, f):
    A,B,C,D,h,k = g
    a,b,c,d,i,j = f
    return (A*a+B*c, A*b+B*d, C*a+D*c, C*b+D*d,
            A*i+B*j+h, C*i+D*j+k)

@cache
def right(g, s):
    return mul(g, S[s])

params = sorted(((a,n-a) for n in range(1,4) for a in range(n+1)),
                key=lambda p: 10*p[0]+6*p[1])
radius = max(6+10*a+6*b for a,b in params)
word = {E: ()}
todo = deque([E])
while todo:
    g = todo.popleft()
    if len(word[g]) == radius:
        continue
    for s in range(3):
        h = right(g,s)
        if h not in word:
            word[h] = word[g]+(s,)
            todo.append(h)
L = {g: len(v) for g,v in word.items()}
def label(g):
    return ''.join(map(str,word[g])) or 'e'
def key(g):
    return (L[g],word[g])

F = {E}
todo = deque([E])
while todo:
    g = todo.popleft()
    for s in (1,2):
        h = right(g,s)
        if h not in F:
            F.add(h)
            todo.append(h)
assert len(F) == 12

def interval(w):
    I = {E}
    for s in word[w]:
        I |= {right(v,s) for v in I}
    return I

@cache
def down(v):
    # For a reduced word P.s, delete its last letter, or delete in P
    # and then multiply by s even when that multiplication shortens.
    if v == E:
        return frozenset()
    s = word[v][-1]
    P = right(v,s)
    D = frozenset({P} | {right(h,s) for h in down(P)})
    assert len(D) == L[v] and all(L[h] < L[v] for h in D)
    return D

def spherical_max(v):
    return all(L[right(v,s)] < L[v] and L[mul(S[s],v)] < L[v]
               for s in (1,2))

@cache
def rprime(x,u):
    # Ordinary R recurrence at 1, using R_{x,u}(1) = [x=u].
    if L[x] >= L[u]:
        return 0
    s = word[u][-1]
    xs, us = right(x,s), right(u,s)
    d = rprime(xs,us)
    return d if L[xs] < L[x] else d + int(xs == us) + int(x == us)

def certify(U,w,x,z):
    I = interval(w)
    IU = interval(U)
    def independent_up(v,I):
        out = set()
        for u in I:
            if L[u] > L[v]:
                d = rprime(v,u)
                assert d in (0,1)
                if d:
                    out.add(u)
        assert out == {u for u in I if v in down(u)}
        return out
    def pairs(v):
        uw = independent_up(v,I)
        uU = independent_up(v,IU)
        qU = L[v]+len(uU)-L[U]
        b = len(uU-uw)
        qw = L[v]+len(uw)-L[w]
        assert qw == qU+1-b
        return (qU,b,qw)
    print("U,w,x,z:", *(label(v) for v in (U,w,x,z)))
    print("x,z (qU,b,qw):", pairs(x), pairs(z))
    print("all upward neighbors of x: (word,(qU,b,qw))",
          [(label(v),pairs(v)) for v in sorted(independent_up(x,I),key=key)])

totals = Counter()
best = {}
def save(tag, priority, data):
    if tag not in best or priority < best[tag][0]:
        best[tag] = (priority,data)

fields = ("coatoms", "tested", "regular_w", "bases", "zero", "new_positive",
          "zero_below_positive", "directly_detected", "noncover_only", "failures")
print("J=empty; per parent: (a,b), length, |IU|, max qU,", *fields)
for a,b in params:
    t = (1,0,0,1,a,b)
    double = {mul(mul(f,t),h) for f in F for h in F}
    U = max(double,key=key)
    assert L[U] == 6+10*a+6*b and spherical_max(U)
    assert sum(L[v] == L[U] for v in double) == 1
    IU = interval(U)
    up = {v:set() for v in IU}
    for v in IU:
        for h in down(v):
            up[h].add(v)
    qU = {v:L[v]+len(up[v])-L[U] for v in IU}
    assert min(qU.values()) == 0
    C = Counter()
    coatoms = {v for v in down(U) if L[v]+1 == L[U]}
    assert coatoms == {v for v in IU if L[v]+1 == L[U]}
    C["coatoms"] = len(coatoms)
    for w in sorted(coatoms,key=key):
        if spherical_max(w):
            continue
        C["tested"] += 1
        I = interval(w)
        assert I <= IU
        uw = {v:up[v] & I for v in I}
        lost = {v:len(up[v])-len(uw[v]) for v in I}
        q = {v:qU[v]+1-lost[v] for v in I}
        assert all(q[v] == L[v]+len(uw[v])-L[w] and q[v] >= 0 for v in I)
        C["bases"] += len(I)
        C["zero"] += sum(d == 0 for d in q.values())
        C["regular_w"] += int(not any(q.values()))
        C["new_positive"] += sum(q[v] > 0 and qU[v] == 0 for v in I)

        # above[v] is the shortest positive z >= v, propagated only via covers.
        above = {}
        for v in sorted(I,key=key,reverse=True):
            if q[v]:
                above[v] = v
                continue
            candidates = [above[y] for y in uw[v] if L[y] == L[v]+1 and y in above]
            if not candidates:
                continue
            z = above[v] = min(candidates,key=key)
            C["zero_below_positive"] += 1
            direct = [y for y in uw[v] if q[y] > 0]
            priority = (L[w],L[v],word[w],word[v])
            if not direct:
                C["failures"] += 1
                save("COUNTEREXAMPLE",priority,(U,w,v,z))
            else:
                C["directly_detected"] += 1
                gap = min(L[y]-L[v] for y in direct)
                C["noncover_only"] += int(gap > 1)
                save("detected example",(-gap,)+priority,(U,w,v,z))
    print((a,b), L[U], len(IU), max(qU.values()), *(C[f] for f in fields),flush=True)
    totals.update(C)
print("totals:", {f:totals[f] for f in fields})
for tag,(_,data) in best.items():
    print(tag)
    certify(*data)
```
