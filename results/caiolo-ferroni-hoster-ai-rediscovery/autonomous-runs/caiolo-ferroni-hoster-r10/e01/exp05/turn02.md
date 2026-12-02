```python
from math import comb
from fractions import Fraction

def solve(tip, n, m):
    N, S = (n, 0) if tip else (3, n)
    states = sorted((a+b+k, k, a, b)
                    for k in (0, 1)
                    for a in range(min(6, N)+1)
                    for b in range(min(6-a, S)+1)
                    if a+b+k <= 6 and (not k or a+b or tip))
    states.append((7, 2, 0, 0))
    h = [None]*len(states)
    h[-1] = [1]
    # D H* = V, with D_st = (-1)^d (1+x+...+x^d), V_st = (-x)^d.
    for i in reversed(range(len(states)-1)):
        r, k, a, b = states[i]
        p = [0]*(8-r)
        p[-1] = (-1)**(7-r)
        for j in range(i+1, len(states)):
            t, l, c, e = states[j]
            if l == 2:
                w = 1
            elif t <= r or k > l or c < a or e < b:
                continue
            else:
                w = comb(N-a, c-a)*comb(S-b, e-b)
                if l == 0:
                    w *= m**(c-a)*2**(e-b)
            d = t-r
            w *= (-1)**d
            for u, v in enumerate(h[j]):
                for s in range(d+1):
                    p[u+s] -= w*v
        assert p[-1] == 0
        h[i] = p[:-1]
    p, g = tuple(h[0]), []
    for i in range(4):
        g.append(p[i]-sum(g[j]*comb(6-2*j, i-j) for j in range(i)))
    assert p == tuple(sum(g[j]*comb(6-2*j, i-j) for j in range(4)
                          if 0 <= i-j <= 6-2*j) for i in range(7))
    return tuple(g), p

def diff(v):
    a = list(v)
    out = []
    while a:
        out.append(a[0])
        a = [y-x for x,y in zip(a,a[1:])]
    return out

def newton(grid):
    rows = [diff(row) for row in grid]
    return list(zip(*(diff(col) for col in zip(*rows))))

def evaluate(tab, u, w):
    return sum(comb(u,i)*comb(w,j)*v for i,row in enumerate(tab)
               for j,v in enumerate(row))

def discriminant(g):
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def stats(tab):
    vals = [v for row in tab for v in row]
    return (tab[0][0], min(vals), min((v for v in vals if v),default=0),
            sum(v == 0 for v in vals), sum(v < 0 for v in vals))

def certificate(tip):
    n0,m0,q = (7,2,6) if tip else (3,3,3)
    print("retained" if tip else "deleted", "base (n,m) =", (n0,m0),
          "base (gamma,H) ascending =", solve(tip,n0,m0), flush=True)
    samples = [[solve(tip,n0+i,m0+j)[0] for j in range(q+1)] for i in range(7)]
    G = [newton([[v[k] for v in row] for row in samples]) for k in range(4)]
    def gamma(u,w):
        return tuple(evaluate(tab,u,w) for tab in G)
    for u,w in [(0,0),(7,q+1),(16,19),(53,103)]:
        assert gamma(u,w) == solve(tip,n0+u,m0+w)[0]
    print("Newton stats: (constant, minimum, minimum nonzero, zeros, negatives)")
    print("gamma coefficient stats", [stats(tab) for tab in G])
    print("base discriminant", discriminant(gamma(0,0)))

    def signed_table(t, sign):
        p,s = t.numerator,t.denominator
        weights = [sign*(-p)**k*s**(3-k) for k in range(4)]
        return [[sum(weights[k]*G[k][i][j] for k in range(4))
                 for j in range(q+1)] for i in range(7)]
    def positive(tab):
        return tab[0][0]>0 and all(v>=0 for row in tab for v in row)
    rats = sorted({Fraction(i,j) for i in range(1,21) for j in range(1,65)},
                  key=lambda z:(z.numerator+z.denominator,z.denominator))
    neg = [t for t in rats if positive(signed_table(t,-1))]
    pos = [t for t in rats if positive(signed_table(t,1))]
    pair = next(((f,s) for f in neg for s in pos if f<s),None)
    print("separators (absolute values)",pair)
    if pair:
        for t,sign in zip(pair,(-1,1)):
            tab = signed_table(t,sign)
            print("at",-t,"sign",sign, "signed denominator-cleared stats",stats(tab))
        for t,sign in [(Fraction(1,8),-1),(Fraction(1),1)]:
            print("fixed separator check",-t,stats(signed_table(t,sign)))

    # The discriminant has bidegree at most (24,4q); this second
    # certificate does not rely on the existence of common separators.
    grid = [[discriminant(gamma(u,w)) for w in range(4*q+1)] for u in range(25)]
    dt = newton(grid)
    print("discriminant Newton stats",stats(dt),flush=True)
    assert evaluate(dt,31,37) == discriminant(gamma(31,37))
    if not positive(dt) and not pair:
        for u in list(range(41))+[80,200,1000,10000]:
            for w in list(range(41))+[80,200,1000,10000]:
                D = discriminant(gamma(u,w))
                if D < 0:
                    print("COUNTEREXAMPLE (tip,n,m,gamma,H,discriminant)",
                          tip,n0+u,m0+w,*solve(tip,n0+u,m0+w),D)
                    return
        print("No negative discriminant on fallback grid")
    print(flush=True)

for tip in (True,False):
    certificate(tip)
```
