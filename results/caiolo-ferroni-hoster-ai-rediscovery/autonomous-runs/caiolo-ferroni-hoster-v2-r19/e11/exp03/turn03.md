```python
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, lcm
import sympy as sp

z = sp.Symbol("z")

def flat_flags(edges, p):
    # A balanced component contributes one dimension to the left nullspace.
    n = len(edges)
    full = (1 << n) - 1
    @cache
    def rank(mask):
        adj = [[] for _ in range(4)]
        for i, (u, v, g) in enumerate(edges):
            if mask >> i & 1:
                adj[u].append((v, g % p))
                adj[v].append((u, pow(g, -1, p)))
        val = [None]*4
        b = 0
        for u in range(4):
            if val[u] is not None:
                continue
            val[u] = 1
            todo, ok = [u], True
            while todo:
                a = todo.pop()
                for v, g in adj[a]:
                    t = val[a]*g % p
                    if val[v] is None:
                        val[v] = t
                        todo.append(v)
                    elif t != val[v]:
                        ok = False
            b += ok
        return 4-b
    assert rank(full) == 4 and all(rank(full ^ (1 << i)) == 4 for i in range(n))
    levels = []
    for j in (1, 2, 3):
        flats = set()
        for basis in combinations(range(n), j):
            mask = sum(1 << i for i in basis)
            if rank(mask) == j:
                flats.add(sum(1 << i for i in range(n) if rank(mask | (1 << i)) == j))
        levels.append(sorted(flats))
    return [(P,L,H) for L in levels[1] for P in levels[0] if P & L == P
            for H in levels[2] if L & H == L]

def gamma(coeff):
    a = list(coeff)
    D, out = len(a)-1, []
    for k in range(D//2+1):
        g = a[k]
        out.append(g)
        for j in range(D-2*k+1):
            a[k+j] -= g*comb(D-2*k,j)
    assert not any(a)
    return tuple(out)

@cache
def engine(n):
    r = n-4
    fact = [factorial(i) for i in range(n+1)]
    B = 1 << (2*n + fact[n].bit_length() + 3)
    nonlast = [(-1)**(d+1)*((B**(d+1)-1)//(B-1)) for d in range(r+1)]
    last = [(-B)**d + nonlast[d] for d in range(r+1)]

    @cache
    def word_value(i,j,k):
        # If primal jumps occur at 1,i,j,k, reverse and complement for the dual.
        w = [int(u not in (1,i,j,k)) for u in range(n,0,-1)]
        pref = [0]
        for x in w:
            pref.append(pref[-1]+x)
        # Expand Q^{-1}R over strict flat chains. Replace each flat test in
        # a block by inclusion-exclusion on its initial rank-zero extensions.
        # With h leading zeros in a block of length l this gives
        # sum_{t<=h} (-1)^t binom(l,t) = (-1)^h binom(l-1,h).
        f = [1]+[0]*n
        for a in range(n):
            if not f[a]:
                continue
            h = 0
            while a+h < n and w[a+h] == 0:
                h += 1
            for b in range(a+h+1,n+1):
                d = pref[b]-pref[a]
                q = (last if b == n else nonlast)[d]
                f[b] += f[a]*comb(b,a)*(-1)**h*comb(b-a-1,h)*q
        return f[n]

    @cache
    def flag_value(a,b,c):
        # Number of permutations inducing one specified primal flat flag
        # of sizes 0,a,b,c,n, grouped by the four jump positions.
        jumps = a*(b-a)*(c-b)*(n-c)
        mass = value = 0
        for i in range(2,a+2):
            u = jumps * (fact[a-1]//fact[a-i+1])
            for j in range(i+1,b+2):
                v = u * (fact[b-i]//fact[b-j+1])
                for k in range(j+1,c+2):
                    cnt = v * (fact[c-j]//fact[c-k+1]) * fact[n-k]
                    mass += cnt
                    value += cnt*word_value(i,j,k)
        return mass, value

    def solve(flag_counts):
        mass = value = 0
        for sizes, mult in flag_counts.items():
            m,v = flag_value(*sizes)
            mass += mult*m
            value += mult*v
        assert mass == fact[n]
        h, rem = divmod(value, fact[n])
        assert rem == 0
        coeff = []
        for _ in range(r):
            a = (h+B//2)%B-B//2
            coeff.append(a)
            h = (h-a)//B
        assert h == 0
        return gamma(coeff)
    return solve

def weighted(flags, extra):
    n = len(extra)
    sizes = {f: f.bit_count()+sum(w for i,w in enumerate(extra) if f >> i & 1)
             for flag in flags for f in flag}
    return engine(n+sum(extra))(Counter(tuple(sizes[f] for f in flag) for flag in flags))

@cache
def euler_data(n):
    a = [1]
    for m in range(2,n-4):
        a = [(k+1)*(a[k] if k<len(a) else 0)+(m-k)*(a[k-1] if k else 0)
             for k in range(m)]
    E = sp.Poly.from_list(gamma(a)[::-1], gens=z)
    d = (n-5)//2
    bounds = []
    for (lo,hi), mult in reversed(E.intervals(eps=sp.Rational(1,10**18))):
        assert mult == 1 and hi < 0
        q = lcm(int(lo.q),int(hi.q))
        l,u = int(lo*q),int(hi*q)
        bounds.append(([q**(d-j)*(l if j%2 else u)**j for j in range(d+1)],
                       [q**(d-j)*(u if j%2 else l)**j for j in range(d+1)]))
    return E,bounds

def changes(signs):
    v = [x for x in signs if x]
    return sum(a!=b for a,b in zip(v,v[1:]))

def certify(n,v):
    assert all(x>0 for x in v)
    G = sp.Poly.from_list(v[::-1], gens=z, domain=sp.QQ)
    st = G.sqf_part().sturm()
    s = sp.sign
    V = (changes([s(f.LC())*(-1)**f.degree() for f in st]),
         changes([s(f.eval(0)) for f in st]), changes([s(f.LC()) for f in st]))
    E,bounds = euler_data(n)
    signs = []
    for lo,hi in bounds:
        if sum(a*b for a,b in zip(lo,v)) > 0:
            signs.append(1)
        elif sum(a*b for a,b in zip(hi,v)) < 0:
            signs.append(-1)
        else:
            signs, cur = [], 1
            for _, mult in reversed(sp.polys.polytools.intervals([E,G])):
                if 0 in mult:
                    signs.append(0 if 1 in mult else cur)
                if mult.get(1,0)%2:
                    cur = -cur
            break
    return st[0].degree(),V,tuple(signs),st[0].degree()-(V[0]-V[1])

control = [(0,1,g) for g in range(1,11)] + [(0,2,1),(1,2,1),(0,3,1),(1,3,2),(2,3,3)]
assert weighted(flat_flags(control,11),[0]*15) == (
    215,304481,16398355,134093488,197156747,27011846)
print("Rank-word QH*=R independently reproduces F11 (2,3).",flush=True)

# Full signed K4: both gains +1,-1 on every pair. Changing from Q to F11
# preserves every cycle balance because products belong to {+1,-1}.
edges = [(i,j,g) for i,j in combinations(range(4),2) for g in (1,-1)]
flags = flat_flags(edges,11)
group = set()
for p in permutations(range(4)):
    for tail in product((1,-1),repeat=3):
        s = (1,)+tail
        group.add(tuple(edges.index((min(p[i],p[j]),max(p[i],p[j]),g*s[i]*s[j]))
                        for i,j,g in edges))

for n in range(12,21):
    seen, polys, certs = set(), {}, Counter()
    reps = 0
    for extra in combinations_with_replacement(range(12),n-12):
        if extra in seen:
            continue
        orbit = {tuple(sorted(p[i] for i in extra)) for p in group}
        seen.update(orbit)
        reps += 1
        counts = tuple(extra.count(i) for i in range(12))
        v = weighted(flags,counts)
        if v not in polys:
            polys[v] = certify(n,v)
        c = polys[v]
        certs[c] += len(orbit)
        if c[-1]:
            print("COUNTEREXAMPLE signed K4 multiplicities",tuple(1+x for x in counts),
                  "edges",edges,"gamma",v,"certificate",c,flush=True)
            raise SystemExit
    assert len(seen) == sum(certs.values()) == comb(n-1,11)
    print("n",n,"assignments",len(seen),"orbits",reps,"distinct gamma",len(polys),
          "mu range",(min(polys)[0],max(polys)[0]),
          "certificates (sqfree degree,V,Euler signs,deficit)",dict(certs),flush=True)
```
