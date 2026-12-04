```python
from bisect import bisect_right
from itertools import product
from math import comb, gcd

def insert(H, u, v):
    if H is None:
        return u, v, 0
    a, b, c = H
    d = gcd(a, u)
    c = gcd(c, (a*v-b*u)//d)
    if a != d:
        y = pow(u//d, -1, a//d)
        b = ((d-y*u)//a)*b + y*v
    return d, b % c if c else b, c

def residue(H, s, v):
    a, b, c = H
    q, r = divmod(s, a)
    return r, (v-q*b) % c if c else v-q*b

def run(n):
    # Complete end and center projections certified in turn 7.
    L = n-6521+1
    end = [(lambda k: 0, lambda k: 0),
           (lambda k: 0, lambda k: 1),
           (lambda k: k % 2, lambda k: (n-k+1) % 2)]
    stop = 3299
    W, V, X, P, Q = [], [], [], [0], [0]
    B = 1
    raw_one = [0]*4
    for k in range(n+1):
        a = -B if k & 1 else B
        for j in range(4):
            raw_one[j] += a
            a *= k
        if k < stop:
            x = n-2*k
            w = B*x**(1-n%2)
            X.append(x*x)
            W.append(w)
            V.append(w*x*x)
            P.append(P[-1]+w)
            Q.append(Q[-1]+w*x*x)
        B = B*(n-k)//(k+1)

    p = 2749
    width = n-3*p+1 if n in (8252,8253) else 0
    fixed = set(range(L)) | set(range(p,p+width))
    lastfixed = max(fixed)
    targets = set()
    joined = []
    pal = 0

    def contribution(k, d):
        s = (-d if k & 1 else d)*W[k]
        return s, s*X[k]

    for left, right in end:
        ds = [left(k)-right(k) for k in range(L)]
        s0 = sum(contribution(k,d)[0] for k,d in enumerate(ds))
        v0 = sum(contribution(k,d)[1] for k,d in enumerate(ds))
        count = 0
        for A, B in product(range(1 << width), repeat=2):
            bit = lambda w,i: (w >> i) & 1
            if width:
                h = width-1
                r = h-3
                g = [right(h-u)-3*bit(B,h-u)+3*bit(A,u)-left(u)
                     for u in range(width)]
                if any(sum((-1)**i*comb(r,i)*g[t+i] for i in range(r+1))
                       for t in range(4)):
                    continue
            count += 1
            inner = [bit(A,i)-bit(B,i) for i in range(width)]
            pal += not any(ds) and not any(inner)
            s = s0 + sum(contribution(p+i,d)[0] for i,d in enumerate(inner))
            v = v0 + sum(contribution(p+i,d)[1] for i,d in enumerate(inner))
            targets.update(((s,v),(-s,-v)))
        joined.append(count)
    print(n, "end/thirds joins by (zero,step,alternating) end:", joined,
          "locally palindromic:", pal, "signed fixed targets:", len(targets),
          flush=True)

    # For k above every fixed layer, the unassigned columns below k
    # exclude BOTH the certified prefix and the exact 2749 inner assignment.
    permitted = {}
    H = None
    for k in range(L,stop):
        if k not in fixed:
            H = insert(H,W[k],V[k])
        if k > lastfixed:
            permitted[k] = H, {residue(H,s,v) for s,v in targets}

    def possible(k,s,v):
        mass = P[k+1]
        if abs(s)>mass:
            return False
        for z,y in ((s,v),(-s,-v)):
            budget = mass+z
            i = bisect_right(P,budget//2,0,k+1)-1
            if y > 2*Q[i]+(budget-2*P[i])*X[i]-Q[k+1]:
                return False
        return True

    roots = [t for t in range(1,stop) if possible(t-1,W[t],V[t])]
    pending = []
    nodes = lat = geom = 0
    for t in roots:
        stack = [(t-1,W[t],V[t])]
        while stack:
            k,s,v = stack.pop()
            nodes += 1
            if k <= lastfixed:
                pending.append(t)
                break
            if not possible(k,s,v):
                geom += 1
                continue
            H,R = permitted[k]
            if residue(H,s,v) not in R:
                lat += 1
                continue
            stack.extend(((k-1,s-W[k],v-V[k]),(k-1,s,v),
                          (k-1,s+W[k],v+V[k])))
    print(n, "largest-index roots",len(roots),"nodes",nodes,
          "geometric/lattice prunes",geom,lat,"unexhausted",pending,
          "exact M0..M3 for F=0 and F=1:",(0,0,0,0),tuple(raw_one),
          flush=True)

for n in (8247,8252,8253):
    run(n)
```
