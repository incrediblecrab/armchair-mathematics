```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import cache, lru_cache
from collections import Counter
from time import monotonic

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def append(g,m):
    return tuple(a | (((m>>v)&1)<<len(g)) for v,a in enumerate(g))+(m,)

H = tuple((1<<((i-1)%6)) | (1<<((i+1)%6)) for i in range(6))
axes = (9,18,36)
def code(g,S):
    return sum(((g[v]>>w)&1)<<i for i,(v,w) in enumerate(combinations(S,2)))

bad1,bad2 = {},{}
for p in permutations(range(6)):
    if p[0]>p[-1]:
        continue
    a = [0]*6
    for v,w in zip(p,p[1:]):
        a[v] |= 1<<w
        a[w] |= 1<<v
    bad1.setdefault(code(a,range(5)),set()).add(a[5])
    if a[4]&32:
        bad2.setdefault((code(a,range(4)),a[4]&15),set()).add(a[5]&15)

@cache
def planes(n):
    U = (1<<(1<<n))-1
    return tuple((U//((1<<(1<<v))+1))<<(1<<v) for v in range(n))

@cache
def classes(n,S):
    r = [(1<<(1<<n))-1]
    for v in S:
        b = planes(n)[v]
        r = [a&~b for a in r]+[a&b for a in r]
    return r

@lru_cache(14000)
def types(g):
    n = len(g)
    ok = (1<<(1<<n))-1
    for S in combinations(range(n),5):
        d = bad1.get(code(g,S))
        if d:
            cl = classes(n,S)
            for x in d:
                ok &= ~cl[x]
    return ok

# Opposite gateways are complete to each connected zero component they
# touch: z'-z-x-i-(i+1)-(i+2) would otherwise be an induced P6. Probe
# the first local implication directly, including both choices of axis end.
for m in axes:
    g = append(append(H,m),64)
    assert not (types(g)>>128)&1  # adjacent only to z, not to x
print("Verified completeness along a zero-zero edge for all three axes.",flush=True)

# For the all-three-axes regime, name one actual gateway per axis,
# then an inclusion-minimal cover of them by zero vertices. Distinct
# zero witnesses in a minimal cover cannot be adjacent: they would see
# exactly the same named gateways, by the preceding P6 test.
cover = [S for k in (1,2,3) for S in combinations(range(1,8),k)
         if all(any(a&(1<<i) for a in S) for i in range(3)) and
         all(any((a&(1<<i)) and not any(b&(1<<i) for b in S if b!=a)
                 for i in range(3)) for a in S)]
def make(E,S):
    g = H
    for i,m in enumerate(axes):
        g = append(g,m+sum(1<<(6+j) for j in range(i) if (j,i) in E))
    for a in S:
        g = append(g,a<<6)
    return g

def isfree(g):
    k = ()
    for i in range(len(g)):
        m = g[i]&((1<<i)-1)
        if not (types(k)>>m)&1:
            return False
        k = append(k,m)
    return True

def key(E,S):
    def f(p):
        return (tuple(sorted(tuple(sorted((p[i],p[j]))) for i,j in E)),
                tuple(sorted(sum(1<<p[i] for i in bits(a)) for a in S)))
    return min(f(p) for p in permutations(range(3)))

def play(g,allowed):
    n = len(g)
    ok = types(g)
    for m in tuple(bits(ok)):
        h = m&63
        if not h:
            if any((g[v]&63) and (g[v]&63) not in allowed for v in bits(m)):
                ok &= ~(1<<m)
            # If the new zero touches a named zero, they see the same
            # named opposite gateways. This follows already from types().
        elif h not in allowed and any((g[v]&63)==0 for v in bits(m) if v>=6):
            ok &= ~(1<<m)
    zero = sum(1<<m for m in bits(ok) if not m&63)
    non = sum(1<<m for m in bits(ok) if m&63 and (m&63) not in allowed)
    edges = [0]*(1<<n)
    for m in bits(ok):
        edges[m] = ok & (~non if not m&63 else ~zero if m&63 not in allowed else -1)
    for S in combinations(range(n),4):
        h,cl = code(g,S),classes(n,S)
        for a in range(16):
            ban = sum(cl[b] for b in bad2.get((h,a),()))
            if ban:
                for m in bits(cl[a]&ok):
                    edges[m] &= ~ban
    A = [a|(1<<i) for i,a in enumerate(g)]+[0]*(1<<n)
    for m in bits(ok):
        A[n+m] = m | ((edges[m]|(1<<m))<<n)
        for v in bits(m):
            A[v] |= 1<<(n+m)
    ps = tuple(combinations_with_replacement(range(n),3))
    ix = {C:i for i,C in enumerate(ps)}
    mv = [tuple({ix[tuple(sorted(t))] for t in product(
        *(tuple(bits(g[v]|(1<<v))) for v in C))}) for C in ps]
    universe = ((1<<n)-1)|(ok<<n)
    W = [universe & ~(A[a]|A[b]|A[c]) for a,b,c in ps]
    roots = [(ix[tuple(sorted(((v-1)%6,v,(v+1)%6)))],1<<((v+3)%6)) for v in range(6)]
    rr = [None]*6
    h = 1
    while True:
        near = {}
        for s in set(W):
            a = 0
            for r in bits(s):
                a |= A[r]
            near[s] = a
        Z = [near[s] for s in W]
        T = []
        for i,s in enumerate(W):
            for d in mv[i]:
                s &= Z[d]
                if not s:
                    break
            T.append(s)
        h += 1
        for i,(d,b) in enumerate(roots):
            if rr[i] is None and not T[d]&b:
                rr[i] = h
        if T==W:
            return rr,ok.bit_count(),sum(x==0 for x in T),h
        W = T

seen,actual = set(),set()
for S in cover:
    ps = tuple(combinations(range(3),2))
    for b in range(8):
        E = tuple(ps[i] for i in bits(b))
        sig = key(E,S)
        seen.add(sig)
        if isfree(make(E,S)):
            actual.add(sig)
print("Inclusion-minimal zero cover types:",cover)
print("All pin cores up to hole symmetries:",len(seen),"P6-free:",len(actual),flush=True)
gate = {m for m in bits(types(H)) if m and (types(append(H,m))>>64)&1}
end = monotonic()+220
for E,S in sorted(actual,key=lambda k:(len(k[1]),k)):
    g = make(E,S)
    for a in (set(axes),gate):
        if monotonic()>end:
            break
        print("Gateway edges",E,"zero masks on gateways",S,
              "permitted gateway masks",len(a),
              "root ranks (mid 0..5), admissible types, globally winning placements, fixed horizon:",
              play(g,a),flush=True)
```
