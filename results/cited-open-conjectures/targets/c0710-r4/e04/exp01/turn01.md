```python
from math import gcd, prod
from itertools import combinations
from sympy import factorint, primerange

cases = {44:(44,40,14), 52:(52,50,36), 53:(51,49,37), 59:(43,31,29)}

def reduce2(x, basis):
    for k in sorted(basis, reverse=True):
        if (x >> k) & 1:
            x ^= basis[k]
    return x

def insert(x, basis):
    x = reduce2(x, basis)
    if x:
        basis[x.bit_length()-1] = x
    return bool(x)

def valuation(n,p):
    assert n
    k = 0
    while n % p == 0:
        k += 1
        n //= p
    return k

def local_class(n,p):
    assert n
    if p == 0:
        return int(n < 0)
    v = valuation(n,p)
    u = n // p**v
    if p == 2:
        unit = {1:0, 7:1, 5:2, 3:3}[u % 8]
    else:
        unit = int(pow(u % p,(p-1)//2,p) != 1)
    return (v & 1) | (unit << 1)

def image(e,p):
    # The descent coordinates are the first two factors X-e_i.
    if p == 0:
        return 1, {1:2}  # signs (++), (+-) for sorted roots
    width = 3 if p == 2 else 2
    target = 3 if p == 2 else 2  # dim E(Q_p)/2E(Q_p)
    b = {}
    for i,t in enumerate(e):
        v = [t-r if j != i else prod(t-h for h in e if h != t)
             for j,r in enumerate(e)]
        insert(local_class(v[0],p) | (local_class(v[1],p)<<width), b)
    if len(b) == target:
        return width,b
    depth = max(valuation(j-i,p) for i,j in combinations(e,2))
    for k in range(-2,depth+5):
        den, step = p**max(0,-k), p**max(0,k)
        for t in e:
            for u in range(1,9 if p == 2 else p):
                if u % p == 0:
                    continue
                # X=t+p^k*u. Multiplication by den^2 preserves squareclasses.
                v = [((t-r)*den + step*u)*den for r in e]
                if 0 in v:
                    continue
                a,c,h = (local_class(z,p) for z in v)
                if a^c^h == 0:
                    insert(a | (c<<width), b)
                    if len(b) == target:
                        return width,b
    raise ArithmeticError(("incomplete local image",e,p,b,target))

def analyze(s,kind,raw):
    raw = sorted(raw)
    shift = raw[0]
    g = gcd(raw[1]-shift,raw[2]-shift)
    scale = prod(int(p)**(int(v)//2) for p,v in factorint(g).items())
    e = tuple((r-shift)//scale**2 for r in raw)
    bad = sorted({2} | {int(p) for i,j in combinations(e,2) for p in factorint(j-i)})
    gens = [-1]+bad
    n = len(gens)
    rows = {}
    cert = []
    for p in [0]+bad:
        w,b = image(e,p)
        cols = [reduce2(local_class(t,p) << (j*w), b)
                for j in range(2) for t in gens]
        for k in range(2*w):
            insert(sum(((z>>k)&1)<<i for i,z in enumerate(cols)), rows)
        cert.append((p,tuple(b[k] for k in sorted(b)),len(rows)))
    # Away from 2 and the root differences, the unramified classes
    # are precisely the local image. Subtract dim E(Q)[2]=2.
    sel_dim = 2*n-len(rows)
    tors_bound, reductions = 0,[]
    for p in primerange(5,100):
        p = int(p)
        if p in bad:
            continue
        squares = {i*i % p for i in range(1,p)}
        order = 1
        for x in range(p):
            y2 = prod(x-r for r in e) % p
            order += 1 if y2 == 0 else 2 if y2 in squares else 0
        new = gcd(tors_bound,order)
        if new != tors_bound:
            reductions.append((p,order))
            tors_bound = new
    print(f"s={s} {kind}: rawX={shift}+{scale}^2*X; roots={e}; "
          f"Selmer_dim={sel_dim}; rank_upper={sel_dim-2}; "
          f"torsion_divides={tors_bound}; reductions={reductions}")
    print("  (place, local image basis, cumulative constraint rank):",cert,flush=True)

for s,D in cases.items():
    pairs = [((s-d)//2,(s+d)//2) for d in D]
    K = {0,1,2,6,8,14,15,29,42,44,45,51,52}
    assert all(i+j == s and j-i == d and {i,j} <= K for (i,j),d in zip(pairs,D))
    print("pairs",s,pairs)
    c = [d*d for d in D]
    analyze(s,"rawX=U",c)
    # P=prod(c); rawX=-P*H, rawY=P*W gives a monic cubic.
    analyze(s,"rawX=-prod(d^2)*H",[-prod(c)//z for z in c])
```
