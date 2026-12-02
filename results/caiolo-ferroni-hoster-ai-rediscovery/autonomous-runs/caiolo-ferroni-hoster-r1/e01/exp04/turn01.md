```python
from functools import cache
from math import comb
from collections import defaultdict
import sympy as S

@cache
def gaussian(h, k, q):
    if k == 0 or k == h:
        return 1
    return gaussian(h-1, k-1, q) + q**k * gaussian(h-1, k, q)

@cache
def compute(a, b, m, n, pg):
    R = a+b-1
    pairs = sorted(((i,j) for i in range(a+1) for j in range(b+1)
                    if i+j < R), key=lambda p: sum(p))
    top = len(pairs)
    ranks = list(map(sum, pairs)) + [R]
    N = top+1

    def ext(h, size, i, k):
        if i > k:
            return 0
        if pg:
            return gaussian(h-i, k-i, size)
        return 1 if k == h else comb(size-i, k-i)

    # Z[s,t] counts type-t extensions of one fixed type-s flat.
    # This row aggregation takes incidence convolution to matrix multiplication.
    Z = [[0]*N for _ in range(N)]
    for s,(i,j) in enumerate(pairs):
        for t,(k,l) in enumerate(pairs):
            Z[s][t] = ext(a,m,i,k)*ext(b,n,j,l)
    for row in Z:
        row[top] = 1

    mu = [[0]*N for _ in range(N)]
    for s in range(N):
        mu[s][s] = 1
        for t in range(s+1,N):
            mu[s][t] = -sum(mu[s][k]*Z[k][t] for k in range(s,t))

    H = [None]*N
    H[top] = [1]
    for s in reversed(range(top)):
        hs = [0]*(R-ranks[s])
        for t in range(s+1,N):
            if not Z[s][t]:
                continue
            d = ranks[t]-ranks[s]
            # (chi^rev)^sgn = (mu^rev Z)^sgn.
            K = [0]*(d+1)
            for k in range(s,t+1):
                if mu[s][k] and Z[k][t]:
                    K[ranks[k]-ranks[s]] += (-1)**d * mu[s][k]*Z[k][t]
            assert sum(K) == 0
            c = 0
            for j in range(d):
                c -= K[j]  # coefficient j after exact division by x-1
                for l,h in enumerate(H[t]):
                    hs[j+l] += c*h
        H[s] = hs

    d = R-1
    g = []
    for i in range(d//2+1):
        g.append(H[0][i]-sum(c*comb(d-2*j,i-j) for j,c in enumerate(g)))
    assert all(H[0][i] == sum(c*comb(d-2*j,i-j) for j,c in enumerate(g)
                               if 0 <= i-j <= d-2*j) for i in range(d+1))
    return tuple(g), tuple(H[0])

u,v = S.symbols("u v")
P = lambda x: S.Poly(x,u,v,domain=S.QQ)
def basis(var,d):
    B = [P(1)]
    for i in range(d):
        B.append((B[-1]*(P(var)-i)).mul_ground(S.Rational(1,i+1)))
    return B

def disc(g):
    if len(g) == 3:
        A,B,C = g
        return B**2-4*A*C
    A,B,C,D = g
    return B**2*C**2-4*A*C**3-4*B**3*D-27*A**2*D**2+18*A*B*C*D

def wedge(terms, swap):
    out = defaultdict(int)
    for (i,j),c in terms.items():
        if swap:
            i,j = j,i
        for k in range(j+1):
            out[i+j-k,k] += c*comb(j,k)
    return {e:c for e,c in out.items() if c}

def stats(terms):
    cs = list(terms.values())
    return (len(cs),sum(c<0 for c in map(int_sign,cs)),min(cs),terms.get((0,0),0))

def int_sign(c):
    return int(S.sign(c))

for a,b,pg in [(3,4,False),(4,4,False),(4,4,True)]:
    m0,n0 = (2,2) if pg else (a,b)
    # A block flag has uniform parameter degree <= h-1. A projective
    # block flag has degree <= that of a complete flag, binom(4,2)=6.
    I,J = (6,6) if pg else (a-1,b-1)
    grid = [[compute(a,b,m0+i,n0+j,pg)[0] for j in range(J+1)]
            for i in range(I+1)]
    B,C = basis(u,I),basis(v,J)
    G = [P(0) for _ in grid[0][0]]
    for i in range(I+1):
        for j in range(J+1):
            w = B[i]*C[j]
            for h in range(len(G)):
                diff = sum((-1)**(i-k+j-l)*comb(i,k)*comb(j,l)*grid[k][l][h]
                           for k in range(i+1) for l in range(j+1))
                G[h] += w.mul_ground(diff)

    print("\nFAMILY",("PG" if pg else "U"),a,b,
          "shift origin",(m0,n0),flush=True)
    for m,n in [(m0,n0),(11,19),(37,5)]:
        g,H = compute(a,b,m,n,pg)
        assert tuple(p.eval({u:m-m0,v:n-n0}) for p in G) == g
        print("parameters",(m,n),"gamma",g,"disc",disc(g))
    D = disc(G)
    terms = D.as_dict()
    print("discriminant bidegree",D.degree_list(),
          "stats = (nonzero coefficients, negative coefficients, minimum, constant)")
    print("whole shifted quadrant",stats(terms))
    if all(c>0 for c in terms.values()) and terms.get((0,0),0)>0:
        print("CERTIFIED: every admissible slice has empty negative set.",flush=True)
        continue
    charts = [stats(wedge(terms,swap)) for swap in (False,True)]
    print("ordered shifted quadrants",charts)
    if all(neg==0 and const>0 for _,neg,_,const in charts):
        print("CERTIFIED by the two charts: every admissible slice has empty negative set.",
              flush=True)
        continue

    fixed = [2,3,4,5,7,8,16,31,64,257,1024] if pg else [m0,m0+1,m0+2,10,20,50,100,1000]
    for m in fixed:
        univ = D.eval(u,m-m0)
        roots = univ.intervals(inf=0,eps=S.Rational(1,16))
        print("fixed",m,"D at second-parameter minimum",univ.eval(0),
              "real root isolators in shifted second parameter",roots,flush=True)
        # Discriminant sign is constant between isolators. Test the first
        # admissible integer in each gap and integers touching isolators.
        cuts = {0}
        for ((lo,hi),mult) in roots:
            cuts.update(range(max(0,int(S.floor(lo))-1),int(S.ceiling(hi))+2))
        for t in sorted(cuts):
            n = t+n0
            if pg:
                while len(S.factorint(n)) != 1:
                    n += 1
            if univ.eval(n-n0)<0:
                g,H = compute(a,b,m,n,pg)
                assert disc(g) == univ.eval(n-n0)
                print("COUNTEREXAMPLE",(a,b,pg,m,n),"H ascending",H,
                      "gamma",g,"exact discriminant",disc(g),flush=True)
                break
```
