```python
from math import comb, factorial
from functools import lru_cache
import sympy as S

# Z is the zeta matrix aggregated by upward flat counts. Write
# A=(Z^rev)^sgn, B=Z^sgn. Then K=(chi^rev)^sgn=A^{-1}B and
# H*=C^{-1}A, C=(B-xA)/(1-x). On a rank gap d, C has weight
# (-1)^d*(1+x+...+x^d). Solve only for the column of the unique top.
@lru_cache(None)
def gamma(k, m, n, s, spine):
    assert k+n >= 6
    states = sorted((i+j+b, b, i, j)
                    for b in (0, 1)
                    for i in range(min(k, 6-b)+1)
                    for j in range(min(n, 6-b-i)+1)
                    if not (b and i+j == 0 and not spine))
    states.append((7, 2, 0, 0))
    H = {}
    for p in reversed(states):
        r,b,i,j = p
        d = 7-r
        h = [0]*d + [(-1)**d]
        for q, hq in H.items():
            R,B,I,J = q
            if R <= r:
                continue
            if B == 2:
                count = 1
            elif B < b or I < i or J < j:
                continue
            else:
                count = comb(k-i,I-i)*comb(n-j,J-j)
                if B == 0:
                    count *= m**(I-i)*s**(J-j)
            gap = R-r
            w = -(-1)**gap*count
            for a,v in enumerate(hq):
                for e in range(gap+1):
                    h[a+e] += w*v
        if d:
            assert h.pop() == 0 and h == h[::-1]
        H[p] = h
    h = H[(0,0,0,0)]
    g = []
    for j in range(4):
        g.append(h[j]-sum(g[i]*comb(6-2*i,j-i) for i in range(j)))
    return tuple(g)

assert gamma(0,2,6,1,True) == (1,114,720,272)  # Boolean rank seven

t,u = S.symbols("t u")
def newton_basis(x,d):
    return [S.Poly(S.prod(x-h for h in range(i)),t,u,domain=S.QQ)/factorial(i)
            for i in range(d+1)]

def interp(f,d,e):
    X = [S.Poly(v,t,u,domain=S.QQ) for v in newton_basis(t,d)]
    Y = [S.Poly(v,t,u,domain=S.QQ) for v in newton_basis(u,e)]
    tab = {(i,j):f(i,j) for i in range(d+1) for j in range(e+1)}
    G = [S.Poly(0,t,u,domain=S.QQ) for _ in range(4)]
    for i in range(d+1):
        for j in range(e+1):
            w = X[i]*Y[j]
            for a in range(4):
                z = sum((-1)**(i-v+j-h)*comb(i,v)*comb(j,h)*tab[v,h][a]
                        for v in range(i+1) for h in range(j+1))
                G[a] += w*z
    for i,j in [(d+2,e+3),(d+5,e+1)]:
        assert tuple(p.eval({t:i,u:j}) for p in G) == f(i,j)
    return G

def disc(g):
    a,b,c,d = g  # ascending powers
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def sturm_info(p):
    seq = p.sturm()
    def variations(vals):
        sig = [v > 0 for v in vals if v != 0]
        return sum(a != b for a,b in zip(sig,sig[1:]))
    return variations([q.eval(0) for q in seq]), variations([q.LC() for q in seq])

for spine in (False,True):
    f = lambda i,j: gamma(3,i+2,4,3,spine)
    G = interp(f,3,0)
    P = S.Poly(disc(G).as_expr(),t)
    print("3*m + 4*3; spine",spine,"gamma in t=m-2:",
          [p.as_expr() for p in G], flush=True)
    print("disc degree, disc(2), Sturm variations at m=2,+inf:",
          P.degree(),P.eval(0),sturm_info(P),flush=True)

# Exact positivity certificate on the integer quadrant. Split each axis
# into singleton integers below a cutoff and one translated half-line.
# Test monomial coefficients after translation on every resulting piece.
def shift(D,axis,offset):
    if not offset:
        return D
    out = {}
    for (i,j),v in D.items():
        h = (i,j)[axis]
        for k in range(h+1):
            key = (k,j) if axis == 0 else (i,k)
            out[key] = out.get(key,0) + v*comb(h,k)*offset**(h-k)
    return {k:v for k,v in out.items() if v}

def fix(D,axis,value):
    out = {}
    for (i,j),v in D.items():
        key = (0,j) if axis == 0 else (i,0)
        out[key] = out.get(key,0) + v*value**((i,j)[axis])
    return {k:v for k,v in out.items() if v}

def cert(D):
    def pos(E):
        return E.get((0,0),0)>0 and min(E.values())>=0
    for a,b in [(0,0),(0,3),(0,6),(2,6),(6,12),(12,24)]:
        pieces = [shift(D,0,a)] + [fix(D,0,i) for i in range(a)]
        if all(pos(shift(E,1,b)) and all(pos(fix(E,1,j)) for j in range(b))
               for E in pieces):
            Q = shift(pieces[0],1,b)
            return (a,b,len(Q),min(Q.values()))
    return None

for equal in (False,True):
    for spine in (False,True):
        if equal:
            f = lambda i,j: gamma(0,2,6+j,2+i,spine)
            d,e = 6,6
            label = "(6+u) pages of size 2+t"
        else:
            f = lambda i,j: gamma(3,2+i,3+j,2,spine)
            d,e = 3,6
            label = "3 pages of size 2+t, 3+u pages of size 2"
        G = interp(f,d,e)
        P = disc(G)
        den,Z = P.clear_denoms(convert=True)
        D = {k:int(v) for k,v in Z.terms()}
        C = cert(D)
        print(label,"spine",spine,"base gamma",f(0,0),
              "disc bidegree",P.degree_list(),"denominator",den,
              "positivity certificate (t-cut,u-cut,terms,min nonzero scaled coeff)",C,
              flush=True)
        if not C:
            sample = list(range(20))+[25,40,80,200,1000,10**5]
            hits = []
            for i in sample:
                E = fix(D,0,i)
                for j in sample:
                    v = sum(w*j**b for (_,b),w in E.items())
                    if v <= 0:
                        g = f(i,j)
                        assert v == den*disc(g)
                        hits.append((i,j,g,disc(g)))
                        break
                if hits:
                    break
            print("nonpositive discriminant on specified grid:",hits,flush=True)
```
