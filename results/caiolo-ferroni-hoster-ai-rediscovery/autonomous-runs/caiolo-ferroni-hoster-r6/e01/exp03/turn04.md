```python
from functools import cache
from math import comb, prod

def disc(g):
    if len(g) == 3:
        a,b,c = g
        return b*b-4*a*c
    d,c,b,a = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

@cache
def setup(q,r):
    m = r-1
    @cache
    def G(n,j):
        if j in (0,n):
            return 1
        return G(n-1,j-1)+q**j*G(n-1,j)

    W = {}
    stable = [s for s in range(1<<(m-1)) if not (s & (s<<1))]
    for mask in range(1<<m):
        ranks = [j+1 for j in range(m) if mask & (1<<j)]
        j,k = (ranks[0],ranks[-1]) if ranks else (0,0)
        mult = prod(G(k-a,b-a) for a,b in zip(ranks,ranks[1:]))
        w = W.setdefault((j,k),[0]*(m//2+1))
        for s in stable:
            if not (s & mask):
                h = s.bit_count()
                w[h] += (-1)**(m-h-len(ranks))*mult

    powers = tuple(q**i for i in range(m))
    D = prod(q**m-p for p in powers)
    for (j,k),w in W.items():
        scale = (q**(comb(m,2)-comb(k,2))*G(k,j)
                 *prod(q**i-1 for i in range(k+1,m+1))) if j else D
        W[j,k] = tuple(scale*v for v in w)
    return powers,W,D

def prefix(x,powers):
    f = [1]
    for p in powers:
        f.append(f[-1]*(x-p))
    return f

def grid(q,r,a,N):
    # q^s=q^a*(1+u), q^(n-s)=q^(r-a)*(1+v); X=q^n.
    # Return the discriminant of D*gamma on 0<=u,v<N.
    powers,W,D = setup(q,r)
    m = r-1
    @cache
    def atX(k):
        X = q**r*k
        fx = prefix(X,powers)
        byj = []
        const = list(W[0,0])
        for j in range(1,m+1):
            b = [0]*len(const)
            for h in range(j,m+1):
                scale = fx[h]//fx[j]
                for i,w in enumerate(W[j,h]):
                    b[i] += scale*w
            for i,v in enumerate(b):
                const[i] += fx[j]*v
            byj.append(b)
        return const,byj
    out = []
    for U in range(1,N+1):
        fz = prefix(q**a*U,powers)
        row = []
        for V in range(1,N+1):
            const,byj = atX(U*V)
            g = const[:]
            for j,b in enumerate(byj,1):
                for i,w in enumerate(b):
                    g[i] -= fz[j]*w
            row.append(disc(g))
        out.append(row)
    atX.cache_clear()
    return out

def diff(v):
    return [b-a for a,b in zip(v,v[1:])]

def newton(v):
    out = []
    while v:
        out.append(v[0])
        v = diff(v)
    return out

def mixed(rows):
    by_u = [newton(row) for row in rows]
    return [v for col in zip(*by_u) for v in newton(list(col))]

def certify(r,a,all_n):
    m = r-1
    e = 4 if m//2 == 3 else 2
    # In q each scaled flag term has degree at most
    # m^2-k^2+j(k-j)+binom(k-j,2)+r*k <= m^2+binom(r,2).
    # In each of u,v its degree is at most k<=m.
    qdeg = e*(m*m+comb(r,2))
    N = e*m+1 if all_n else 1
    shifts = (2,3,4,8)
    rows = [mixed(grid(q,r,a,N)) for q in range(2,qdeg+max(shifts)+2)]
    valid = set(shifts)
    for series in zip(*rows):
        v = list(series)
        for h in shifts:
            if min(v[:h-1]) <= 0:
                valid.discard(h)
        for order in range(qdeg+1):
            for h in tuple(valid):
                if v[h-2] < 0:
                    valid.discard(h)
            v = diff(v)
        assert not any(v), ("degree bound failed",r,a)
    print("rank",r,"s0",a,"all n" if all_n else "n=r",
          "q degree bound",qdeg,"uv coefficients",N*N,
          "valid positive Newton shifts",sorted(valid),
          "constant at q=2",rows[0][0],flush=True)

for a in range(1,7):
    certify(7,a,True)
for r in (5,6):
    for a in range(1,r):
        certify(r,a,False)
```
