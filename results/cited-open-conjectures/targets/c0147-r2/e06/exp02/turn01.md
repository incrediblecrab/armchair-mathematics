```python
from collections import Counter
from functools import cache
from itertools import permutations, product
from math import comb, factorial

def transpose(u):
    return tuple(sum(r > j for r in u) for j in range(max(u, default=0)))

def subshapes(u, p=()):
    yield p
    i = len(p)
    if i < len(u):
        for r in range(1, 1 + min(u[i], p[-1] if p else u[i])):
            yield from subshapes(u, p + (r,))

def scan(mu, k, target):
    # target is lambda', so ordinary omega turns the desired Schur
    # coefficient into a three-variable alternant coefficient.
    rho = transpose(mu)
    n = sum(mu)
    assert len(target) == 3 and sum(target) == n
    cells = [(r-1-j, sum(s > j for s in mu[i+1:]))
             for i, r in enumerate(mu) for j in range(r)]
    D = sum(a + k*(l+1) - 1 for a,l in cells)
    H = min(D, D//2 + 2)

    # In N variables, (2.5) has at most (2N)^n signed summands.
    # A Weyl alternant adds at most N! copies. Division by (1-q)^n
    # gives this absolute coefficient bound through degree H.
    N = target[0]
    bound = factorial(N) * (2*N)**n * comb(n-1+H, n-1)
    bits = (2*bound+1).bit_length()
    B = 1 << bits
    mask = (1 << (bits*(H+1))) - 1

    # q=B modulo B^(H+1) evaluates rational series exactly: 1-B^r
    # is a unit. Balanced digits recover the FINAL signed coefficients
    # by the bound above, with no bound needed on intermediate values.
    @cache
    def factors(signature):
        v = 1
        for r,e in signature:
            if r > H:
                continue
            if e > 0:
                for _ in range(e):
                    v = (v - (v << (bits*r))) & mask
            else:
                for _ in range(-e):
                    s = r
                    while s <= H:
                        v = (v + (v << (bits*s))) & mask
                        s *= 2
        return v

    def sig(c):
        return tuple(sorted((r,e) for r,e in c.items() if e))

    shapes = sorted(subshapes(rho), key=sum)
    idx = {o:i for i,o in enumerate(shapes)}
    size = list(map(sum, shapes))
    root = idx[rho]
    edges = [[] for _ in shapes]
    bcell = []
    for o in shapes:
        col = transpose(o)
        bcell.append([[(k*(r-j-1) + col[j]-i,
                        k*(r-j) + col[j]-i-1) for j in range(r)]
                      for i,r in enumerate(o)])

    # P_{o/i}(z) = z^(|o|-|i|) prod_{R\C} b_i(c)/b_o(c),
    # for horizontal strips, at Macdonald parameters (q^k,q).
    for oi,o in enumerate(shapes):
        for pad in product(*(range(lo,hi+1)
                             for lo,hi in zip(o[1:]+(0,), o))):
            inner = tuple(r for r in pad if r)
            ii = idx[inner]
            rows = [h for h,r in enumerate(o) if r != pad[h]]
            cols = {j for h in rows for j in range(pad[h],o[h])}
            c = Counter()
            for h in rows:
                for j in range(pad[h]):
                    if j not in cols:
                        u,v = bcell[ii][h][j]
                        x,y = bcell[oi][h][j]
                        c[u] += 1
                        c[v] -= 1
                        c[x] -= 1
                        c[y] += 1
            edges[oi].append((ii,size[oi]-size[ii],factors(sig(c))))

    terms = []
    for p in permutations(range(3)):
        w = tuple(target[h]-h+p[h] for h in range(3))
        if min(w) >= 0:
            inv = sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
            terms.append((w,(-1)**inv))
    alphas = {w[0] for w,_ in terms}
    gammas = {w[2] for w,_ in terms}
    S = len(shapes)

    def advance(f, lo, hi):
        for j in range(k):
            g = [0]*S
            for oi in range(S):
                if lo <= size[oi] <= hi:
                    v = 0
                    for ii,d,psi in edges[oi]:
                        x = f[ii]
                        if x and j*d <= H:
                            z = x if psi == 1 else (psi*x & mask)
                            v += z << (bits*j*d)
                    g[oi] = v & mask
            f = g
        return f

    # First alphabet block: y3. Last block: y1, branched backwards.
    f = [0]*S
    f[idx[()]] = 1
    first = advance(f, 0, max(gammas))
    last = [0]*S
    last[root] = 1
    for j in reversed(range(k)):
        g = [0]*S
        for oi,x in enumerate(last):
            if x:
                for ii,d,psi in edges[oi]:
                    if size[ii] >= n-max(alphas) and j*d <= H:
                        z = x if psi == 1 else (psi*x & mask)
                        g[ii] += z << (bits*j*d)
        last = [x & mask for x in g]

    v = 0
    for gamma in sorted(gammas):
        start = [x if sz == gamma else 0 for sz,x in zip(size,first)]
        mid = advance(start, gamma, n-min(alphas))
        for (alpha,beta,gam),sign in terms:
            if gam == gamma:
                v += sign*sum(mid[i]*last[i] for i in range(S)
                              if size[i] == n-alpha)
    e = Counter(a+1+k*l for a,l in cells)
    e[1] -= n
    v = (v*factors(sig(e))) & mask
    low = []
    for _ in range(H+1):
        x = ((v+B//2) % B) - B//2
        assert abs(x) <= bound
        low.append(x)
        v = (v-x) >> bits
    coef = [low[min(d,D-d)] for d in range(D+1)]
    assert low == coef[:H+1], ("reciprocity", mu,k)
    return coef

# One-row control: lambda=(3,2,1), s_lambda(1,q,q^2)=q^4(1+q)^2(1+q^2).
def mul(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return c

control = [0]*4 + [1]
for r in range(1,7):
    control = mul(control,[1]*r)
for f in ([1,1],[1,1],[1,0,1]):
    control = mul(control,f)
row = scan((6,),3,(3,2,1))
assert row == control+[0]*(len(row)-len(control))
print("one-row control passed", flush=True)

for a in (4,5,6):
    for k in (3,4):
        mu = (a,a,4,3)+(1,)*(a-4)
        f = scan(mu,k,(a+2,a+1,a))
        D = len(f)-1
        nz = [d for d,x in enumerate(f) if x]
        neg = [(d,x) for d,x in enumerate(f) if x < 0]
        print(dict(a=a,k=k,D=D,support=(min(nz),max(nz)) if nz else None,
                   nonzeros=len(nz),first=f[nz[0]:nz[0]+4] if nz else [],
                   central=f[D//2],sum_coefficients=sum(f),negative=neg),
              flush=True)
```
