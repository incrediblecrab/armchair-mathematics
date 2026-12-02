```python
from collections import Counter
from functools import cache
from itertools import accumulate
from math import comb, gcd
from time import monotonic

@cache
def gb(q,n,j):
    if not 0 <= j <= n: return 0
    if j in (0,n): return 1
    return gb(q,n-1,j-1) + q**j*gb(q,n-1,j)

def model(q,d):
    @cache
    def cores(b,c):
        out = []
        for u in range(b+1):
            N = []
            for j in range(min(c,u),-1,-1):
                n = gb(q,c,j)*gb(q**d,b-j,u-j)-sum(gb(q,l,j)*v for l,v in N)
                assert n >= 0
                if n:
                    N.append((j,n))
                    out.append((u,j,n))
            assert sum(v for _,v in N) == gb(q**d,b,u)
        return out

    @cache
    def lift(a,v,e):
        return gb(q,a,v)*q**(v*e)

    def children(a,b,c):
        for u,j,m in cores(b,c):
            for v in range(a+1):
                yield (v,u,j), m*lift(a,v,c-j)

    @cache
    def solve(a,b,c):
        n = a+b
        if n == 0: return (1,), (1,)
        if a == 0 and b != c: return solve(0,b,b)
        rows = [[0]*(s//2+1) for s in range(n)]
        for (v,u,j),m in children(a,b,c):
            s = v+u
            if s == n:
                assert (v,u,j,m) == (a,b,c,1)
                continue
            row = rows[s]
            f = solve(v,u,j)[0]
            for i,y in enumerate(f):
                row[i] += m*y
        diff,z = [0]*(n+2),[0]*(n+1)
        for s,half in enumerate(rows):
            gap = n-s
            sign = (-1)**(gap+1)
            for i,y in enumerate(half+half[:(s+1)//2][::-1]):
                y *= sign
                diff[i] += y
                diff[i+gap+1] -= y
                z[i+gap] -= y
        f = tuple(accumulate(diff[:-1]))
        h = tuple(i+j for i,j in zip(f,z))
        assert f == f[::-1] and h[-1] == 0 and h[:-1] == h[-2::-1]
        return f[:n//2+1], h[:-1]
    return children,solve

def check():
    mul = ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
    def sc(p,m):
        return sum(mul[m][(p>>(2*i))&3]<<(2*i) for i in range(4))
    U = set(range(16))
    R = {sum(((p>>i)&1)<<(2*i) for i in range(4)) for p in range(16)}
    pts = {min(sc(p,m) for m in (1,2,3)) for p in (U|R)-{0}}
    lines = {p:[sc(p,m) for m in range(4)] for p in pts}
    flats = [frozenset({0})]
    seen = set(flats)
    for W in flats:
        for p,L in lines.items():
            if p not in W:
                T = frozenset(i^j for i in W for j in L)
                if T not in seen:
                    seen.add(T)
                    flats.append(T)
    flats.sort(key=len)
    rank = [(len(W).bit_length()-1)//2 for W in flats]
    ty = []
    for W,n in zip(flats,rank):
        B = W & U
        b = (len(B).bit_length()-1)//2
        ty.append((n-b,b,len(B & R).bit_length()-1))
    children,solve = model(2,2)
    mu,H = [],[]
    pairs = 0
    for J,W in enumerate(flats):
        sub = [i for i in range(J) if flats[i] <= W]
        pairs += len(sub)+1
        assert dict(Counter(ty[i] for i in sub+[J])) == dict(children(*ty[J]))
        m = {i:-sum(mu[u].get(i,0) for u in sub) for i in sub}
        m[J] = 1
        mu.append(m)
        h = [0]*rank[J] if J else [1]
        for i in sub:
            g = rank[J]-rank[i]
            ker = [0]*(g+1)
            for u in sub+[J]:
                if i in mu[u]:
                    ker[rank[u]-rank[i]] += (-1)**g*mu[u][i]
            assert sum(ker) == 0
            for t,y in enumerate(accumulate(ker[:-1])):
                for s,w in enumerate(H[i]):
                    h[s+t] -= y*w
        H.append(h)
        assert tuple(h) == solve(*ty[J])[1]
    print("DIRECT points, rank histogram, comparable pairs, H ascending:",
          len(pts),sorted(Counter(rank).items()),pairs,H[-1],flush=True)

def prim(a):
    while a and not a[-1]: a.pop()
    if not a: return []
    g = gcd(*a)
    return [v//g for v in a]

def sturm(p):
    seq = [prim(list(p))]
    if len(p)>1:
        seq.append(prim([i*p[i] for i in range(1,len(p))]))
    while len(seq[-1])>1:
        a,b = seq[-2][:],seq[-1]
        if b[-1]<0: b = [-y for y in b]
        while len(a)>=len(b):
            shift = len(a)-len(b)
            g = gcd(a[-1],b[-1])
            m,v = b[-1]//g,a[-1]//g
            a = [m*t for t in a]
            for i,y in enumerate(b): a[i+shift] -= v*y
            while a and not a[-1]: a.pop()
        if not a: break
        seq.append(prim([-y for y in a]))
    def V(vals):
        s = [y>0 for y in vals if y]
        return sum(i!=j for i,j in zip(s,s[1:]))
    return len(seq[-1])-1, (V([a[-1]*(-1)**(len(a)-1) for a in seq]),
                             V([a[0] for a in seq]), V([a[-1] for a in seq]))

def scan():
    check()
    start = monotonic()
    total = roots = reps = 0
    for q in (2,3):
        for d in range(2,9):
            children,solve = model(q,d)
            for r in range(7,25):
                for k in range(2,r):
                    if monotonic()-start>255:
                        print("PAUSE first untested (q,d,r,k)",(q,d,r,k),
                              "cases, negative roots, repeated-root cases",total,roots,reps,flush=True)
                        return
                    h = solve(r-k,k,k)[1]
                    D = r-1
                    g = []
                    for i in range(D//2+1):
                        g.append(h[i]-sum(y*comb(D-2*j,i-j) for j,y in enumerate(g)))
                    while g and not g[-1]: g.pop()
                    assert g[0]>0
                    gd,v = sturm(g)
                    layers = [(1,len(g)-1,v)]
                    if gd:
                        from sympy import Poly, symbols
                        t = symbols("t")
                        layers = []
                        for p,m in Poly.from_list(g[::-1],t).sqf_list()[1]:
                            u,w = sturm([int(y) for y in reversed(p.all_coeffs())])
                            assert u==0
                            layers.append((m,p.degree(),w))
                    one = D-2*(len(g)-1)
                    neg = one+2*sum(m*(v[0]-v[1]) for m,_,v in layers)
                    if neg!=D or (q,d,r,k)==(2,2,7,3):
                        print("FAIL" if neg!=D else "SAMPLE",(q,d,r,k),
                              "H ascending",h,"gamma ascending",g,"layers",layers,
                              "multiplicity at -1, at 0, nonpositive count",one,0,neg,flush=True)
                    if neg!=D: return
                    roots += neg
                    total += 1
                    reps += int(gd!=0 or one>1)
            print("PASS field",q,d,"cumulative cases, negative roots, repeated-root cases",
                  total,roots,reps,"seconds",round(monotonic()-start,1),flush=True)
            solve.cache_clear()
    print("COMPLETE",total,roots,reps,flush=True)

scan()
```
