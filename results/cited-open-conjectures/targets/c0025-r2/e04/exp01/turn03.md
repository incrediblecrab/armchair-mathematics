```python
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
from random import Random
from sympy.combinatorics import Permutation, PermutationGroup

I = bytes(range(24))
def tab(p):
    return p + bytes(range(24, 256))
def cycles(p):
    seen = set()
    out = []
    for i in I:
        if i not in seen:
            c = []
            while i not in seen:
                seen.add(i)
                c.append(i)
                i = p[i]
            out.append(c)
    return sorted(out, key=lambda c: -len(c))
def shape(p):
    return tuple(sorted(map(len, cycles(p))))
def power(p, e):
    q = bytearray(I)
    for c in cycles(p):
        for j, i in enumerate(c):
            q[i] = c[(j+e) % len(c)]
    return bytes(q)
def mask_image(p, w):
    v = 0
    while w:
        b = w & -w
        v |= 1 << p[b.bit_length()-1]
        w ^= b
    return v

shift = bytes(list(range(1,23)) + [0,23])
inv = bytes([23] + [(-pow(j,-1,23)) % 23 for j in range(1,23)] + [0])
tr = bytes([0,3,2,1,19,5,13,18,8,9,10,11,12,6,17,22,20,14,7,4,16,23,15,21])
gens = [shift, inv, tr]
G24 = PermutationGroup([Permutation(list(g)) for g in gens])
G23 = G24.stabilizer(23)
poly = sum(1 << i for i in [11,9,7,6,5,1,0])
code = [0]
for j in range(12):
    code += [w ^ (poly << j) for w in code]
code = {w | ((w.bit_count() & 1) << 23) for w in code}
octads = {w for w in code if w.bit_count() == 8}
dodecads = {w for w in code if w.bit_count() == 12}
full = (1 << 24)-1
star = 1 << 23
assert len(octads) == 759 and len(dodecads) == 2576
assert all({mask_image(g,w) for w in octads} == octads for g in gens)

def subsets(m,k):
    return {sum(1 << i for i in s) for s in combinations(range(m),k)}
def parts(*ws):
    return tuple(sorted(ws))
sextets = set()
for t in subsets(24,4):
    s = parts(t, *(w ^ t for w in octads if w & t == t))
    assert len(s) == 6 and sum(s) == full
    sextets.add(s)
trios = {parts(w,v, full ^ w ^ v) for w in octads for v in octads
         if w < v and not (w & v)}
assert len(sextets) == 1771 and len(trios) == 3795

def chain(K,x):
    seq = [(u, c[j-1] if j else -1) for c in cycles(x) for j,u in enumerate(c)]
    _, sg = K.schreier_sims_incremental(base=[u for u,_ in seq])
    strong = [bytes(g.array_form) for g in sg]
    stages, prod = [], 1
    for u,prev in seq:
        if all(g == I for g in strong):
            break
        T = {u:I}
        q = deque([u])
        tables = [tab(g) for g in strong]
        while q:
            k = q.popleft()
            for g,tg in zip(strong,tables):
                v = g[k]
                if v not in T:
                    T[v] = T[k].translate(tg)
                    q.append(v)
        stages.append((u,prev,T))
        prod *= len(T)
        strong = [g for g in strong if g[u] == u]
    assert prod == K.order()
    return stages

def transport(x,S,y,just_one):
    ty = tab(y)
    def rec(j,t):
        tt = tab(t)
        if j == len(S):
            return int(x.translate(tt) == t.translate(ty))
        u,prev,T = S[j]
        if prev < 0:
            hs = T.values()
        else:
            h = T.get(t.index(y[t[prev]]))
            if h is None:
                return 0
            hs = (h,)
        ans = 0
        for h in hs:
            ans += rec(j+1,h.translate(tt))
            if just_one and ans:
                return 1
        return ans
    return rec(0,I)

def closure(gens):
    T = [tab(g) for g in gens]
    V, q = {I}, deque([I])
    while q:
        p = q.popleft()
        for t in T:
            x = p.translate(t)
            if x not in V:
                V.add(x)
                q.append(x)
    return V
def key(c):
    return ".".join(f"{i}^{c.count(i)}" if c.count(i)>1 else str(i)
                    for i in sorted(set(c)))

for m,K,N in [(23,G23,10200960),(24,G24,244823040)]:
    assert K.order() == N
    print("\nG=M%d order=%d" % (m,N), flush=True)
    rng = Random(1600+m)
    reps = {shape(I):I}
    # Powers supply rare involutions: an absent random sample is not
    # evidence of an absent class. Only an exact mass sum ends the search.
    for _ in range(3200):
        x = bytes(K.coset_unrank(rng.randrange(N)).array_form)
        c = shape(x)
        if c in reps:
            continue
        d = lcm(*c)
        for e in range(1,d+1):
            if d % e == 0:
                y = power(x,e)
                reps.setdefault(shape(y), y)
    rows = []
    for c,x in sorted(reps.items(),key=lambda z:(lcm(*z[0]),z[0])):
        d = lcm(*c)
        if d == 1:
            cent = norm = N
            split = mass = 1
        else:
            S = chain(K,x)
            units = [e for e in range(1,d) if gcd(e,d)==1]
            cent = transport(x,S,x,False)
            aut = 1 + sum(transport(x,S,power(x,e),True) for e in units if e!=1)
            norm = cent * aut
            assert len(units)%aut == 0 and N%norm == 0
            split = len(units)//aut
            mass = (N//norm)*len(units)
        rows.append((x, c, mass))
        print(len(rows)-1, key(c[24-m:]), "C",cent,"Ncyc",norm,
              "ordinary classes",split,"size each",N//cent,"total",mass, flush=True)
    assert sum(mass for _,_,mass in rows) == N, ("incomplete",m,N-sum(r[2] for r in rows))
    # Each shape is now proved to be exactly one rational conjugacy class.
    if m == 23:
        actions = [
            ("point",subsets(23,1)), ("duad",subsets(23,2)),
            ("heptad",{w^star for w in octads if w & star}),
            ("octad",{w for w in octads if not w & star}),
            ("11-set",{w^star for w in dodecads if w & star}),
            ("triad",subsets(23,3))]
        subgroup = closure([shift, bytes([(2*j)%23 for j in range(23)]+[23])])
        name, h_expected = "23:11",253
    else:
        actions = [
            ("point",subsets(24,1)), ("duad",subsets(24,2)),
            ("octad",octads), ("dodecad bisection",{parts(w,full^w) for w in dodecads}),
            ("sextet",sextets), ("triad",subsets(24,3)), ("trio",trios)]
        subgroup = closure([shift,inv])
        name, h_expected = "PSL2(23)",6072
    assert len(subgroup) == h_expected
    kg = [bytes(g.array_form) for g in K.generators]
    def report(name,deg,fix):
        # Burnside verifies the invariant object family is a single orbit.
        assert sum(f*mass for f,(_,_,mass) in zip(fix,rows)) == N
        missed = [j for j,f in enumerate(fix) if not f]
        D = sum(rows[j][2] for j in missed)
        print(name,"degree",deg,"|H|",N//deg,"missed",missed,"D",D,
              "delta",Fraction(D,N),"325D-89|G|",325*D-89*N,flush=True)
    for name0,A in actions:
        def fixed(p):
            if isinstance(next(iter(A)),int):
                return sum(mask_image(p,w)==w for w in A)
            return sum(parts(*(mask_image(p,w) for w in obj)) == obj for obj in A)
        if isinstance(next(iter(A)),int):
            assert all(all(mask_image(g,w) in A for w in A) for g in kg)
        else:
            assert all(all(parts(*(mask_image(g,w) for w in obj)) in A for obj in A)
                       for g in kg)
        report(name0,len(A),[fixed(p) for p,_,_ in rows])
    assert all(K.contains(Permutation(list(p))) for p in
               ([shift,bytes([(2*j)%23 for j in range(23)]+[23])] if m==23 else [shift,inv]))
    hist = Counter(shape(p) for p in subgroup)
    fix = []
    for _,c,mass in rows:
        a,b = hist[c]*N, len(subgroup)*mass
        assert a%b == 0
        fix.append(a//b)
    report(name,N//len(subgroup),fix)
```
