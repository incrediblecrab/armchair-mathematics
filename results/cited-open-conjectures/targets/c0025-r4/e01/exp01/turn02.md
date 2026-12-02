```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt
from random import Random
from sympy.combinatorics import Permutation, PermutationGroup

cycles = [(3,17,10,7,9),(4,13,14,19,5),(8,18,11,12,23),(15,20,22,21,16)]
a = Permutation(list(range(1,23)) + [0,23])
b = Permutation([[i-1 for i in c] for c in cycles], size=24)
M = PermutationGroup(a,b)
groups = {"M23": M, "M22": M.stabilizer(22)}
assert [K.order() for K in groups.values()] == [10200960,443520]
I = tuple(range(24))

def arr(p):
    return tuple(p(i) for i in I)

def move(w,p):
    return sum(1 << p[i] for i in I if w >> i & 1)

for exps in ([11,9,7,6,5,1,0], [11,10,6,5,4,2,0]):
    poly = sum(1 << i for i in exps)
    code = [0]
    for i in range(12):
        row = poly << i
        row |= (row.bit_count() % 2) << 23
        code += [w ^ row for w in code]
    S = set(code)
    if all(move(w,arr(b)) in S for w in code):
        break
else:
    raise ValueError("No invariant extended Golay code")
assert len(S) == 4096 and min(w.bit_count() for w in S if w) == 8
assert all(move(w,arr(a)) in S for w in S)

def cyc(p):
    seen = set()
    out = []
    for i in I:
        if i not in seen:
            C = []
            j = i
            while j not in seen:
                C.append(j)
                seen.add(j)
                j = p[j]
            out.append(C)
    return sorted(out, key=lambda C: -len(C))

def compose(p,q):
    return tuple(p[z] for z in q)

# Count conjugators taking p to q. At each level the transversal
# enumerates extensions of the already prescribed point images.
def transporter(K,p):
    chain = []
    L = K
    for C in cyc(p):
        for j,x in enumerate(C):
            if L.order() == 1:
                break
            trans = [(t(x),arr(t)) for t in L.orbit_transversal(x)]
            chain.append((x, C[j-1] if j else None, len(C), trans))
            L = L.stabilizer(x)
        if L.order() == 1:
            break
    def count(q, first=False):
        periods = {x:len(C) for C in cyc(q) for x in C}
        def go(i,r):
            if i == len(chain):
                return int(all(r[p[x]] == q[r[x]] for x in I))
            x,prev,period,trans = chain[i]
            forced = None if prev is None else q[r[prev]]
            ans = 0
            for z,t in trans:
                y = r[z]
                if (forced is not None and y != forced) or periods[y] != period:
                    continue
                ans += go(i+1,compose(r,t))
                if first and ans:
                    return 1
            return ans
        return go(0,I)
    return count

def rational_classes(K,name):
    order = int(K.order())
    rng = Random(271828)
    gens = [arr(x) for x in K.generators]
    p = I
    rows = [(1,I,1)]
    seen = {}
    mass = 1
    from math import lcm
    for _ in range(20000):
        for j in range(7):
            p = compose(p,rng.choice(gens))
        n = lcm(*(len(c) for c in cyc(p)))
        if n == 1:
            continue
        # Both Mathieu groups have one rational class per element
        # order except for order four in M22. The final mass check
        # independently certifies that none were missed.
        old = seen.setdefault(n,[])
        if old and (name != "M22" or n != 4 or len(old) == 2):
            continue
        if any(f(p,True) for f in old):
            continue
        f = transporter(K,p)
        c = f(p)
        powers = [I]
        for j in range(1,n):
            powers.append(compose(p,powers[-1]))
        units = [j for j in range(1,n) if gcd(j,n) == 1]
        normal_units = sum(f(powers[j],True) for j in units)
        size,rem = divmod(order*len(units),c*normal_units)
        assert not rem
        # For the only potentially duplicated order, inverse fusion
        # also has to be tested if inversion is not inner on <p>.
        old.append(lambda q,first, f=f, n=n, units=units:
                   any(f(power(q,j),True) for j in units))
        rows.append((n,p,size))
        mass += size
        assert mass <= order
        if mass == order:
            return rows
    raise ValueError((name,"incomplete rational-class mass",mass,order))

def power(p,n):
    r = I
    for _ in range(n):
        r = compose(p,r)
    return r

@lru_cache(None)
def ways(sig, norm, total):
    if norm < 0 or total*total > norm*sum(l for l,r in sig):
        return 0
    if not sig:
        return int(norm == total == 0)
    l,r = sig[0]
    b = isqrt(norm//l)
    return sum(ways(sig[1:], norm-l*x*x, total-l*x)
               for x in range(-b,b+1) if x%4 == r)

# Leech coordinates are scaled by sqrt(8). The two distinguished
# vectors are v=(1^23,5), w=(1^23,-3); u=4(e_22+e_23).
# Co3 fixes v, Co2 fixes w, and McL fixes (v,u).
def fixed(p, action):
    mc = action == "McL"
    norm = 48 if action == "Co2" else 32
    special = {23,22} if mc else {23}
    cs = cyc(p)
    assert all(p[i] == i for i in special)
    masks = [(sum(1<<i for i in C),len(C)) for C in cs if C[0] not in special]
    signatures = Counter()
    for w in code:
        if any(w & mask not in (0,mask) for mask,l in masks):
            continue
        for m in (0,1):
            t = tuple(sorted(((l,(m+2*int(bool(mask&w)))%4) for mask,l in masks),
                             reverse=True))
            r = (m+2*((w>>23)&1))%4
            s = (m+2*((w>>22)&1))%4 if mc else -1
            signatures[m,t,r,s] += 1
    ans = 0
    for (m,t,r,s),mult in signatures.items():
        for z in range(-isqrt(norm),isqrt(norm)+1):
            if z%4 != r:
                continue
            total = 8 + (4*z if action=="Co2" else -4*z)
            if total%8 != 4*m:
                continue
            y = -2-z if mc else 0
            if mc and y%4 != s:
                continue
            ans += mult*ways(t,norm-z*z-y*y,total-z-y)
    return ans

for h,actions in [("M23",[("Co3",48600),("Co2",4147200)]),
                  ("M22",[("McL",2025)])]:
    K = groups[h]
    rows = rational_classes(K,h)
    for g,degree in actions:
        counts = sorted((n,size,fixed(p,g)) for n,p,size in rows)
        print(g,h,"(element order, rational class size in H, fixed cosets):",
              counts,flush=True)
        assert counts[0] == (1,1,degree)
        assert all(k>0 for n,s,k in counts)
        order = int(K.order())*degree
        non = sum(Fraction(degree*s,k) for n,s,k in counts)
        assert non.denominator == 1
        D = order-int(non)
        print(g,h,"degree",degree,"|G|",order,"D",D,
              "delta",Fraction(D,order),"margin",325*D-89*order,flush=True)
```
