```python
from math import sqrt
from collections import defaultdict
from functools import cache

def slices(fs, n, balanced):
    size = 1 << (n-1)
    groups = defaultdict(list)
    for f in fs:
        groups[f.bit_count()].append(f)
    for f in fs:
        candidates = groups[size-f.bit_count()] if balanced else fs
        for g in candidates:
            if f & ~g == 0:
                yield f | (g << size)

def orbit_reps(todo, n):
    masks = []
    for j in range(n-1):
        m = sum(1 << x for x in range(1<<n) if (x >> j) & 3 == 1)
        masks.append((1<<j, m))
    while todo:
        f = todo.pop()
        stack = [f]
        while stack:
            t = stack.pop()
            for d, m in masks:
                v = (t ^ (t >> d)) & m
                u = t ^ v ^ (v << d)
                if u in todo:
                    todo.remove(u)
                    stack.append(u)
        yield f

def walsh(f, n):
    w = [1-2*((f>>x)&1) for x in range(1<<n)]
    for j in range(n):
        d = 1<<j
        for x in range(1<<n):
            if not x & d:
                w[x], w[x+d] = w[x]+w[x+d], w[x]-w[x+d]
    return w

def signum(x):
    return int(x>0)-int(x<0)

@cache
def strict(D,a,b,m,l):
    # Sign of 2 D^4 (lambda^4 - m lambda^2 - l).
    c = a**3 + 2*a*b*D - m*a*D**2
    e = a*a*b*D + b*b*D**2 - m*b*D**3 - l*D**4
    p, q, disc = c*a + 2*e, c, a*a + 4*b*D
    if not q or not disc: return p>0
    if not p or signum(p)==signum(q): return q>0
    return signum(p)*signum(p*p-q*q*disc)>0

fs = [0,1]
for n in range(1,7):
    D = 1<<n
    balanced = set(slices(fs,n,True))
    total, reps, eligible, hits = len(balanced), 0, 0, 0
    best, witness = -1, None
    for f in orbit_reps(balanced,n):
        reps += 1
        w = walsh(f,n)
        assert not w[0]
        inf = [w[1<<i] for i in range(n)]
        assert min(inf)>=0
        if sum(inf)<=D: continue
        supp = [s for s in range(D) if w[s]]
        for H in range(D):
            eligible += 1
            a = sum(inf[i] for i in range(n) if H>>i & 1)
            b = sum(inf)-a
            pairs = {((s&H).bit_count(), (s&~H).bit_count()) for s in supp}
            good = all(strict(D,a,b,m,l) for m,l in pairs)
            lam = (a+sqrt(a*a+4*b*D))/(2*D)
            rho = max((m+sqrt(m*m+4*l))/2 for m,l in pairs)
            score = lam*lam/rho
            if score>best:
                best, witness = score,(hex(f),hex(H),a,b,sorted(pairs))
            if good:
                hits += 1
                if hits<=2:
                    print("CERTIFICATE",n,hex(f),hex(H),a,b,D,sorted(pairs),flush=True)
    print("n, labeled balanced, orbits, eligible orbit/splits, strict hits, best lambda²/rho, witness:",
          n,total,reps,eligible,hits,round(best,9),witness,flush=True)
    if n<6:
        fs = list(slices(fs,n,False))
```
