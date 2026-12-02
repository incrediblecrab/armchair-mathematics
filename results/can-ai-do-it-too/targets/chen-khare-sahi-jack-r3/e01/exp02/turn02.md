```python
from functools import cache
from itertools import permutations, combinations
from collections import Counter
import sympy as S

u = S.symbols("u")
base = S.Integer(2)

@cache
def parts(d):
    return tuple((a,b,d-a-b) for a in range(d,-1,-1)
                 for b in range(min(a,d-a),-1,-1) if 0 <= d-a-b <= b)

@cache
def orbit(p):
    return tuple(sorted(set(permutations(p))))

def dom(p,r):
    return p[0] >= r[0] and p[2] <= r[2]

@cache
def squeeze(p):
    out = Counter()
    for e in orbit(p):
        for i,j in combinations(range(3),2):
            h = e[i]-e[j]
            for s in range(1,h):
                f = list(e)
                f[i] -= s
                f[j] += s
                if f[0] >= f[1] >= f[2]:
                    out[tuple(f)] += h
    return out

@cache
def jack(p,t):
    ps = parts(sum(p))
    def eig(r):
        return sum(a*(a-1)//2 for a in r)+t*(2*r[0]+r[1])
    c = {}
    for r in ps:
        if r == p:
            c[r] = S.Integer(1)
        elif dom(p,r):
            c[r] = S.cancel(t*sum(v*squeeze(q)[r] for q,v in c.items())/(eig(p)-eig(r)))
    z = S.prod((j+(3-i)*t)/(p[i]-1-j+t*(1+sum(a>j for a in p[i+1:])))
               for i in range(3) for j in range(p[i]))
    assert S.cancel(sum(len(orbit(r))*v for r,v in c.items())-z) == 0
    return S.Matrix([S.cancel(c.get(r,0)/z) for r in ps])

def parse(s):
    return tuple(map(int,s.ljust(3,"0")))

def diff(label,t):
    p,r = map(parse,label.split("/"))
    assert sum(p)==sum(r) and dom(p,r)
    return sum(p),jack(p,t)-jack(r,t)

def mul(d,A,h,B):
    ps = parts(d+h)
    out = Counter()
    for r,x in zip(parts(d),A):
        for q,y in zip(parts(h),B):
            if x and y:
                for a in orbit(r):
                    for b in orbit(q):
                        v = tuple(i+j for i,j in zip(a,b))
                        if v[0]>=v[1]>=v[2]:
                            out[v] += x*y
    return d+h,S.Matrix([out[p] for p in ps])

specs = {
    3: ["42/33","411/321","21/111 21/111","33/321"],
    4: ["53/44","2/11 321/222","21/111 32/311","521/431","44/431"],
    5: ["64/55","21/111 421/331","21/111 331/322","622/532",
        "631/541","32/311 32/311","55/541"]
}

def bernstein_min(poly,h):
    p = S.Poly(poly,u,domain=S.QQ)
    m = p.degree()
    assert p.nth(0) != 0
    return min(sum(p.nth(i)*h**i*S.binomial(j,i)/S.binomial(m,i)
                   for i in range(j+1))/p.nth(0) for j in range(m+1))

certs = {}
for k,terms in specs.items():
    cols = []
    for term in terms:
        d,V = 0,S.Matrix([1])
        for token in term.split():
            d,V = mul(d,V,*diff(token,base))
        assert d == 2*k
        cols.append(V)
    B = S.Matrix.hstack(*cols)
    d,Z = diff(terms[0],base+u)
    ps = parts(d)
    top = (k+1,k-1,0)
    rows = [i for i,p in enumerate(ps) if dom(top,p)][:-1]
    M = B.extract(rows,range(B.cols))
    det = M.det()
    assert M.is_square and det != 0
    coeff = (M.inv()*Z.extract(rows,[0])).applyfunc(S.cancel)
    assert all(S.cancel(v)==0 for v in B*coeff-Z)
    assert [v.subs(u,0) for v in coeff] == [1]+[0]*(len(coeff)-1)
    reduced = [S.cancel(v/(u if j else 1)) for j,v in enumerate(coeff)]
    assert all(v.subs(u,0)>0 for v in reduced)
    certs[k] = reduced
    print("k",k,"basis rank",M.rows,"minor determinant",det,
          "\ncoefficient derivatives:",[v.diff(u).subs(u,0) for v in coeff],
          "\nexact rational-function identity verified",flush=True)

# For each c_0(u), c_i(u)/u, certify its numerator and denominator
# stay of their initial signs throughout the same explicit interval.
for m in range(1,100):
    h = S.Rational(1,2**m)
    bounds = {}
    for k,fs in certs.items():
        bounds[k] = tuple(min(bernstein_min(f.as_numer_denom()[j],h) for f in fs)
                          for j in (0,1))
    if all(min(b)>0 for b in bounds.values()):
        print("Certified common interval: 2 <= tau <=",2+h)
        for k,b in bounds.items():
            print("k",k,"minimum normalized Bernstein coefficients (numerators, denominators):",b)
        break
else:
    raise ArithmeticError("No common interval certified")
```
