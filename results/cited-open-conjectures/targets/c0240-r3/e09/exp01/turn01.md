```python
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import gcd, lcm
from collections import Counter

# Each point (a,b,c) represents a*u+b*v+c/M in Q/Z.
templates = [
    ("4+1", 1, [(i,0,0) for i in range(4)] + [(0,1,0)]),
    ("3+2", 1, [(i,0,0) for i in range(3)] + [(i,1,0) for i in range(2)]),
    ("2+2+1, order 2", 2, [(0,0,0),(0,0,1),(1,0,0),(1,0,1),(0,1,0)]),
    ("3+1+1, order 3", 3, [(0,0,i) for i in range(3)] + [(1,0,0),(0,1,0)]),
]

def representatives(M, D):
    F = sorted({(a-i-x, b-j-y, (c-k-z) % M)
                for a,b,c in D for i,j,k in D for x,y,z in D})
    lines = set()
    for f,h in combinations(F, 2):
        a,b,c = (x-y for x,y in zip(f,h))
        if not (a or b):
            continue
        if a < 0 or (a == 0 and b < 0):
            a,b,c = -a,-b,-c
        g = gcd(a,b)
        for j in range(g):
            lines.add((a//g, b//g, Q(M*j-c, M*g) % 1))
    lines = sorted(lines)
    P = 1009
    assert all(max(abs(a),abs(b),h.denominator) < P for a,b,h in lines)
    points = set()

    def add(u,v):
        n = lcm(M,u.denominator,v.denominator)
        points.add((n,int(u*n)%n,int(v*n)%n))

    # Off all lines; one generic point per connected line; every intersection.
    add(Q(1,P), Q(1,P*P))
    for idx,(a,b,h) in enumerate(lines):
        if b:
            x = pow(a,-1,abs(b)) if abs(b)>1 else 0
            y = (1-a*x)//b
        else:
            x,y = 1,0
        assert a*x+b*y == 1
        def on_line(z):
            add(x*h+b*z, y*h-a*z)
        on_line(Q(1,P))
        for r,t,f in lines[:idx]:
            k = r*b-t*a
            assert abs(k) < P
            if k:
                base = f-(r*x+t*y)*h
                for j in range(abs(k)):
                    on_line((base+j)/k)

    reps = {}
    for n,u,v in sorted(points):
        def val(form):
            a,b,c = form
            return (a*u+b*v+c*(n//M)) % n
        dv = tuple(map(val,D))
        if len(set(dv)) != 5:
            continue
        labels = {}
        sig = tuple(labels.setdefault(w,len(labels)) for w in map(val,F))
        reps.setdefault(sig,(n,dv))
    return len(lines), len(points), reps.values()

def clique(vertices, wm, need):
    vertices = sorted(vertices, key=lambda h: (wm[h].bit_count(),h))
    adj = []
    for i,h in enumerate(vertices):
        adj.append(sum(1<<j for j,k in enumerate(vertices)
                       if i != j and wm[h] & wm[k]))

    def search(pool, k):
        if not k:
            return []
        if pool.bit_count() < k:
            return None
        order, bounds = [], []
        left, color = pool, 0
        while left:
            color += 1
            avail = left
            while avail:
                bit = avail & -avail
                i = bit.bit_length()-1
                left ^= bit
                avail = (avail ^ bit) & ~adj[i]
                order.append(i)
                bounds.append(color)
        for i,bound in zip(reversed(order),reversed(bounds)):
            if bound < k:
                break
            tail = search(pool & adj[i], k-1)
            if tail is not None:
                return [vertices[i]]+tail
            pool ^= 1<<i
        return None

    return search((1<<len(vertices))-1,need)

def test(n,D,stats):
    X = sorted({(a-b)%n for a in D for b in D})
    xi = {x:i for i,x in enumerate(X)}
    shifts = sorted({(x-d)%n for x in X for d in D})
    si = {t:i for i,t in enumerate(shifts)}
    point = [sum(1<<si[(x-d)%n] for d in D) for x in X]
    wm = {0:(1<<len(shifts))-1}
    for d in D:
        sub = [0]
        for a in D:
            i = xi[(a-d)%n]
            extra = []
            for h in sub:
                k = h | (1<<i)
                wm[k] = wm[h] & point[i]
                extra.append(k)
            sub += extra

    # Test every selected pair difference, not just the run step. This
    # avoids assuming a separate two-witness theorem. Signs are translates.
    for s in X:
        if s == 0 or s > (-s)%n:
            continue
        anchor = (1<<xi[0]) | (1<<xi[s])
        W = wm[anchor]
        r = W.bit_count()
        stats["anchors_r"+str(r)] += 1
        if r == 1:
            continue
        eligible = [h for h,m in wm.items()
                    if m & W and h.bit_count()<5 and m.bit_count()>=2]
        stats["max_eligible"] = max(stats["max_eligible"],len(eligible))
        if len(eligible) <= 32:
            stats["count_pruned"] += 1
            continue
        eligible.remove(anchor)
        stats["clique_tests"] += 1
        found = clique(eligible,wm,32)
        if found is None:
            continue
        holes = [tuple(x for i,x in enumerate(X) if h>>i & 1)
                 for h in [anchor]+found]
        assert len(set(holes)) == 33
        cert = []
        for h,k in combinations_with_replacement(holes,2):
            U = set(h)|set(k)
            possible = [(min(U)-d)%n for d in D] if U else [0]
            cert.append(next(t for t in possible if all((x-t)%n in D for x in U)))
        print("COUNTEREXAMPLE", "n",n,"D",D,"s",s,"holes",holes,
              "shifts in upper-triangular row order",cert,flush=True)
        return True
    return False

for name,M,D in templates:
    lines,points,reps = representatives(M,D)
    print(name,"torus lines",lines,"parameter samples",points,
          "valid equality patterns",len(reps),flush=True)
    stats = Counter()
    for n,dv in reps:
        if test(n,dv,stats):
            raise SystemExit
    print(name,dict(sorted(stats.items())),flush=True)
print("All run-template patterns exhausted; no 33-clique.")
```
