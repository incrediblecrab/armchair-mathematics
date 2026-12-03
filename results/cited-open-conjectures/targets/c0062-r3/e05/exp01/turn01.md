```python
from functools import cache
from itertools import product, accumulate
from collections import Counter
from math import comb, factorial

@cache
def parts(n, m):
    if not n:
        return ((),)
    return tuple((i,) + z for i in range(min(n, m), 0, -1)
                 for z in parts(n-i, i))

@cache
def dom(x, y):
    return sum(x) == sum(y) and all(sum(x[:j]) >= sum(y[:j])
                                     for j in range(1, len(y)+1))

@cache
def steps(x, m):
    return tuple(tuple(i for i in y if i) for y in
                 product(*(range(v, w+1) for v, w in zip(x[1:]+(0,), x)))
                 if sum(y) == sum(x)-m)

@cache
def factors(x, y):
    # Horizontal branching for monic P: product of b_y(cell)/b_x(cell)
    # over old cells in a changed row but not a changed column.
    z = Counter()
    for i, v in enumerate(y):
        if v == x[i]:
            continue
        for c in range(1, v+1):
            l = sum(w >= c for w in y[i+1:])
            if sum(w >= c for w in x[i+1:]) != l:
                continue
            a, A = v-c, x[i]-c
            for key, sign in (((a,l+1),1), ((A+1,l),1),
                              ((a+1,l),-1), ((A,l+1),-1)):
                z[key] += sign
    return tuple((a,b,e) for (a,b),e in z.items() if e)

def trim(v):
    while v and not v[-1]:
        v.pop()
    return tuple(v)

def add(v, w, sign=1):
    r = list(v) + [0]*max(0, len(w)-len(v))
    for j, b in enumerate(w):
        r[j] += sign*b
    return trim(r)

def mul(v, w):
    if not v or not w:
        return ()
    r = [0]*(len(v)+len(w)-1)
    for i,a in enumerate(v):
        for j,b in enumerate(w):
            r[i+j] += a*b
    return trim(r)

@cache
def hl(x, y):
    if x == y:
        return (1,)
    if not dom(x,y):
        return ()
    out = ()
    for v in steps(x,y[0]):
        g = hl(v,y[1:])
        if not g:
            continue
        for a,b,e in factors(x,v):
            if a == 0:
                assert e > 0
                for _ in range(e):
                    g = add(g,(0,)*b+g,-1)
        out = add(out,g)
    return out

def layers(lam, mu):
    n = sum(lam)
    Q = sum(comb(v,2) for v in lam)
    I = sorted(x for x in parts(n,n) if dom(lam,x) and dom(x,mu))
    inv = {}
    for x in I:
        g = (1,) if x == mu else ()
        for y, v in inv.items():
            if dom(x,y):
                g = add(g,mul(hl(x,y),v),-1)
        inv[x] = g
    # Degree bounds before HL inversion: integral monomial coordinates of
    # J have q-degree <= Q and t-degree <= n+n(lam). Each branching ratio
    # has degree zero at infinity in either variable.
    T = n + sum(i*v for i,v in enumerate(lam)) + max(map(len,inv.values()))-1
    B = T+1
    # Certified signed Kronecker digits. On |q|=|t|=1/2 each b_y/b_x
    # has modulus <=9, and there are at most Q such ratios along a tableau
    # path (charge each old cell to a newly added cell to its right).
    # At most n! tableaux, and the integral hook multiplier has norm <=2^n.
    norm = sum(sum(map(abs,v)) for v in inv.values())
    bits = 4+n+Q+T+factorial(n).bit_length()+4*Q+norm.bit_length()
    W = bits*B*(Q+1)
    mask = (1<<W)-1
    def times(v, a, b, e):
        g = bits*(a*B+b)
        assert g > 0
        if e > 0:
            for _ in range(e):
                v = (v-(v<<g)) & mask
        else:
            for _ in range(-e):
                j = g
                while j < W:
                    v = (v+(v<<j)) & mask
                    j *= 2
        return v
    @cache
    def mac(x,y):
        if x == y:
            return 1
        if not dom(x,y):
            return 0
        out = 0
        for v in steps(x,y[0]):
            g = mac(v,y[1:])
            if g:
                for a,b,e in factors(x,v):
                    g = times(g,a,b,e)
                out += g
        return out & mask
    V = 0
    for x,w in inv.items():
        if w:
            v = sum(c << (bits*j) for j,c in enumerate(w))
            V = (V + mac(lam,x)*v) & mask
    mac.cache_clear()
    for i,w in enumerate(lam):
        for c in range(1,w+1):
            V = times(V,w-c,1+sum(v >= c for v in lam[i+1:]),1)
    if V >> (W-1):
        V -= 1<<W
    half = 1<<(bits-1)
    H = []
    for a in range(Q+1):
        f = []
        for b in range(B):
            digit = (V+half) % (2*half)-half
            f.append(digit)
            V = (V-digit)>>bits
        H.append(trim([(-1)**j*sum(f[b]*comb(b,j) for b in range(j,B))
                       for j in range(B)]))
    assert V == 0
    return H

def certify(lam,mu,control):
    n = sum(lam)
    h = layers(lam,mu)
    Q = len(h)-1
    L = max(0,max(map(len,h))-1-n)
    p = max([0]+[n-1-j for row in h for j,c in enumerate(row[:n]) if c])
    @cache
    def bulk(a,D):
        return sum(c*comb(D+n-j-1,n-j-1) for j,c in enumerate(h[a][:n]) if c)
    @cache
    def finite(a,D):
        return (-1)**D*sum(h[a][j]*comb(j-n,D) for j in range(n+D,len(h[a])))
    def A(i,k,d):
        return sum(bulk(a,d-a*k)+finite(a,d-a*k) for a in range(min(i,Q)+1))
    k0,d0,want = control
    got = A(d0//k0,k0,d0)
    assert got == want, (lam,mu,got,want)
    print("layers",lam,mu,"Q,L,p",Q,L,p,"control",got,flush=True)
    stats = Counter()
    failures = []
    def diffs(v):
        out = []
        while v:
            out.append(v[0])
            v = [b-a for a,b in zip(v,v[1:])]
        return out
    def point(v,k,d):
        if v < 0:
            raise ArithmeticError(("NEGATIVE: independently verify",lam,mu,k,d,v))
    def line(fun, start, coord, label):
        for z in range(start,start+65):
            vals = [fun(j) for j in range(z,z+p+1)]
            for j,v in enumerate(vals,z):
                point(v,*coord(j))
            if min(diffs(vals)) >= 0:
                stats["certified lines"] += 1
                stats["peeled line points"] += z-start
                return
        failures.append((label,start))
    for i in range(Q):
        def val(s,r):
            k = s+r+1
            return A(i,k,i*k+s)
        for s in range(L+1):
            for k in range(s+1,L+1):
                point(A(i,k,i*k+s),k,i*k+s)
                stats["small-k points"] += 1
            line(lambda k: A(i,k,i*k+s),L+1,lambda k:(k,i*k+s),(i,s))
        S,R = L+1,0
        for peel in range(65):
            grid = [[val(s,r) for r in range(R,R+p+1)] for s in range(S,S+p+1)]
            for u,row in enumerate(grid,S):
                for v,c in enumerate(row,R):
                    point(c,u+v+1,i*(u+v+1)+u)
            cross = [diffs(col) for col in zip(*(diffs(row) for row in grid))]
            if min(min(col) for col in cross) >= 0:
                stats["certified quadrants"] += 1
                stats["quadrant peels"] += peel
                break
            line(lambda r:val(S,r),R,lambda r:(S+r+1,i*(S+r+1)+S),(i,"s",S))
            S += 1
            line(lambda s:val(s,R),S,lambda s:(s+R+1,i*(s+R+1)+s),(i,"r",R))
            R += 1
        else:
            failures.append((i,"quadrant"))
    # Exterior d=Qk+s, s>=0 with no constraint s<k. Prove the full
    # polynomial part vanishes identically by interpolation in (s,k).
    assert all(sum(bulk(a,(Q-a)*k+s) for a in range(Q+1)) == 0
               for k in range(1,p+2) for s in range(p+1))
    for s in range(L+1):
        for k in range(1,L+1):
            point(A(Q,k,Q*k+s),k,Q*k+s)
        point(finite(Q,s),L+1,Q*(L+1)+s)
    print("certificate",lam,mu,sorted(stats.items()),"exterior offset",L,
          "unresolved",len(failures),failures[:8],flush=True)

certify((6,4,4,1),(5,4,3,2,1),(256,3712,166784847049909576380255))
certify((7,5,5,2),(5,4,4,3,3),(256,6016,28299231414970659172294636512521267))
```
