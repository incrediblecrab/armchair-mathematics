```python
from functools import cache
from math import comb
from time import monotonic

def cat(r):
    return comb(2*r, r)//(r+1)

def fill(m, t):
    a = (t+1)*comb(2*(m-1)+t+1, m-1)
    q, r = divmod(a, 2*(m-1)+t+1)
    assert r == 0
    return q

def inclusion_exclusion(m, t):
    # j simultaneously present internal ears must have nonconsecutive tips.
    return sum((-1)**j * comb(t-j, j) * cat(m+t-1-j)
               for j in range(t//2+1))

def setup(k):
    chords = [(i,j) for i in range(k) for j in range(i+2,k)]
    bit = {c: 1<<h for h,c in enumerate(chords)}
    @cache
    def projected(i,j):
        if j-i <= 1:
            return (0,)
        return tuple(a|b|bit.get((i,s),0)|bit.get((s,j),0)
                     for s in range(i+1,j)
                     for a in projected(i,s) for b in projected(s,j))
    traces = projected(0,k)
    assert len(set(traces)) == len(traces) == cat(k-1) and 0 in traces
    ts = {}
    for a in traces:
        hidden = {s for (i,j),b in bit.items() if a&b for s in range(i+1,j)}
        ts[a] = k-1-len(hidden)
        assert ts[a] == k-1-a.bit_count()
    masks = [a for a in traces if a]
    # Prefer high-degree vertices when greedily making disjoint color classes.
    masks.sort(key=lambda a: (-sum(bool(a&b) for b in masks_ref), a)) if False else None
    incidence = [sum(1<<i for i,a in enumerate(masks) if a&b) for b in bit.values()]
    def neighbors(a):
        u = 0
        while a:
            b = a & -a
            u |= incidence[b.bit_length()-1]
            a ^= b
        return u
    masks.sort(key=lambda a: (-neighbors(a).bit_count(), a))
    incidence = [sum(1<<i for i,a in enumerate(masks) if a&b) for b in bit.values()]
    adj = [neighbors(a) ^ (1<<i) for i,a in enumerate(masks)]
    return chords, masks, [ts[a] for a in masks], adj

def decision(adj, weights, target, seconds):
    # Find a clique strictly above target, or prove there is none.
    end = monotonic()+seconds
    calls = 0
    def visit(P, left, chosen):
        nonlocal calls
        calls += 1
        if calls % 64 == 1 and monotonic() >= end:
            raise TimeoutError
        if left < 0:
            return chosen
        remaining = P
        residual = weights.copy()
        budget = left
        while remaining:
            avail = remaining
            color = []
            while avail:
                b = avail & -avail
                i = b.bit_length()-1
                color.append(i)
                avail &= ~(b|adj[i])
            cost = min(residual[i] for i in color)
            if cost > budget:
                break
            budget -= cost
            for i in color:
                residual[i] -= cost
                if residual[i] == 0:
                    remaining ^= 1<<i
        # A heavier clique must use some vertex still having uncovered weight.
        while remaining:
            i = remaining.bit_length()-1
            b = 1<<i
            remaining ^= b
            P ^= b
            result = visit(P & adj[i], left-weights[i], chosen+(i,))
            if result is not None:
                return result
        return None
    try:
        witness = visit((1<<len(adj))-1, target, ())
        return ("EXCESS" if witness is not None else "EXACT"), witness, calls
    except TimeoutError:
        return "TIMEOUT", None, calls

def coeffs(k, t, m0):
    # With x=m-m0, these are the ascending coefficients of
    # (2/C_m)*prod_{s=1}^{k-3}(m+s+1)*w(m,t).
    p = [t+1]
    for s in range(1,k-2):
        c,d = (2*m0+s-1,2) if s<t else (m0+s+1,1)
        p = [c*v+d*u for v,u in zip(p+[0], [0]+p)]
    return p

def run(k, deadline):
    chords, masks, ts, adj = setup(k)
    e = 1<<chords.index((0,2))
    star = [i for i,a in enumerate(masks) if a&e]
    for m in range(1,51):
        assert all(fill(m,t) == inclusion_exclusion(m,t) for t in range(1,k))
        assert sum(fill(m,t) for t in ts)+fill(m,k-1) == cat(m+k-2)
        assert sum(fill(m,ts[i]) for i in star) == cat(m+k-3)
    print("k", k, "nonempty traces", len(masks), "star traces", len(star),
          "IE, partition and star identities checked for m=1..50", flush=True)
    m0 = 15-k
    poly = {t:coeffs(k,t,m0) for t in set(ts)}
    for m in (m0,m0+1,m0+8):
        D = 2
        for s in range(1,k-2):
            D *= m+s+1
        for t,p in poly.items():
            assert cat(m)*sum(v*(m-m0)**j for j,v in enumerate(p)) == D*fill(m,t)
    jobs = [("n=15", [fill(m0,t) for t in ts]),
            ("limit", [(t+1)*2**t for t in ts])]
    jobs += [(f"coef{j}", [poly[t][j] for t in ts]) for j in range(1,k-3)]
    passed = set()
    for tag,w in jobs:
        remaining = deadline-monotonic()
        if remaining < 1:
            break
        target = sum(w[i] for i in star)
        if tag == "limit":
            assert target == 4**(k-2)
        if tag == "n=15":
            assert target == cat(12)
        status, I, calls = decision(adj,w,target,min(18,remaining))
        print(k,tag,status,"star",target,"nodes",calls,flush=True)
        if status == "EXACT":
            passed.add(tag)
        if I is not None:
            assert all(masks[i]&masks[j] for h,i in enumerate(I) for j in I[:h])
            print("witness weight",sum(w[i] for i in I),
                  "t-histogram",[sum(ts[i]==t for i in I) for t in range(1,k-1)],flush=True)
            sizes = list(range(15,100)) + [k+2**j for j in range(7,15)]
            for n in sizes:
                size = sum(fill(n-k,ts[i]) for i in I)
                if size > cat(n-3):
                    print("COUNTEREXAMPLE n,k,size,star",n,k,size,cat(n-3))
                    print("selected chord sets",[[c for j,c in enumerate(chords)
                                                  if masks[i]&(1<<j)] for i in I],flush=True)
                    return True
        if status == "TIMEOUT" and tag.startswith("coef"):
            break
    if len(passed)==len(jobs):
        print("CERTIFIED all finite n>=15 and limit, k =", k,flush=True)
    return False

deadline = monotonic()+245
for k in (7,8,9):
    if monotonic() >= deadline or run(k,deadline):
        break
```
