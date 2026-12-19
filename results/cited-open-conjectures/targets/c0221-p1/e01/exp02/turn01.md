```python
from functools import cache
from fractions import Fraction
from math import gcd, lcm

@cache
def monomials(x, y, n):
    if min(x, y) < 0 or x + y < n or (x + y - n) % 2:
        return ()
    if n == 0:
        return ((),) if x == y == 0 else ()
    return tuple(((i, j),) + rest
                 for i in range(x + 1) for j in range(y + 1) if (i + j) % 2
                 for rest in monomials(x - i, y - j, n - 1))

def raise_col(M, j, a, b):
    x, y = M[j]
    return M[:j] + ((x + a, y + b),) + M[j+1:]

def insert(piv, v):
    for i, x in enumerate(v):
        if not x:
            continue
        if i not in piv:
            g = gcd(*v[i:]) * (1 if x > 0 else -1)
            piv[i] = [z // g for z in v]
            return i
        w = piv[i]
        g = gcd(x, w[i])
        a, b = w[i] // g, x // g
        tail = [a*z - b*u for z, u in zip(v[i+1:], w[i+1:])]
        g = gcd(*tail)
        v[i:] = [0] + ([z // g for z in tail] if g > 1 else tail)
    return None

def kernel_columns(piv, n):
    cols = []
    for f in range(n):
        if f in piv:
            continue
        v = [Fraction(int(i == f)) for i in range(n)]
        for i in sorted(piv, reverse=True):
            w = piv[i]
            v[i] = -sum((w[j]*v[j] for j in range(i+1, n)), Fraction()) / w[i]
        den = lcm(*(x.denominator for x in v))
        cols.append([int(x*den) for x in v])
    return cols

def factors_poly(factors):
    p = [1]
    for s in factors:
        p = [a + s*b for a, b in zip(p + [0], [0] + p)]
    return p

def system(d):
    M = sorted(monomials(d, d, 4), key=lambda m: (sum(m[-1]), m))
    equations = []
    factors = tuple(range(3, 2*d-4, 2))
    for k in (2, 4, 6, 8):
        for a in range(k+1):
            b = k-a
            for T in monomials(d-a, d-b, 4):
                terms = []
                for j, t in enumerate(T):
                    # Normalized divided powers, c_1=1, c_t=c_(t-2)/(1+(t-2)q).
                    # For k>2 clear the same denominator prod(1+s*q) in every row.
                    used = range(sum(t)+2, sum(t)+k, 2)
                    assert all(s in factors for s in used)
                    p = [1] if k == 2 else factors_poly(s for s in factors if s not in used)
                    terms.append((raise_col(T, j, a, b), p))
                equations.append((k, terms))
    return M, equations, len(factors)-1

def block(M, equations, degree, kind, flip):
    # Split the two boundary coefficients by row interchange. On the first
    # three columns use trivial, alternating, or one half of standard S3.
    names, E = {}, {}
    for m in M:
        x, y = m[-1]
        if x+y == 1:
            t = m[:3] if x else tuple((v,u) for u,v in m[:3])
            s = 1 if x else flip
            T = tuple(sorted(t))
            inv = sum(t[i] > t[j] for i in range(3) for j in range(i+1,3))
            parity = (-1)**inv
            if kind == "sym":
                terms = [(0,s)]
            elif kind == "alt":
                terms = [(0,s*parity)] if len(set(T)) == 3 else []
            elif t[0] == t[1]:
                terms = []
            elif len(set(T)) == 2:
                terms = [(0,s*(1 if t[0] < t[1] else -1))]
            else:
                # Antisymmetry in (12), with alternating projection zero:
                # v(t)=sgn(t)*h_(t[2]), and h_0+h_1+h_2=0.
                i = T.index(t[2])
                terms = [(i,s*parity)] if i < 2 else [(0,-s*parity),(1,-s*parity)]
            E[m] = {names.setdefault((T,i),len(names)): w for i,w in terms}
        else:
            a = min(2,x)
            b = 2-a
            T = m[:3] + ((x-a,y-b),)
            row = {}
            for j in range(3):
                for i,w in E[raise_col(T,j,a,b)].items():
                    row[i] = row.get(i,0)-w
            E[m] = {i:w for i,w in row.items() if w}

    n = len(names)
    piv = {}
    for k,terms in equations:
        if k != 2:
            continue
        row = [0]*n
        for m,_ in terms:
            for i,w in E[m].items():
                row[i] += w
        insert(piv,row)
    K = kernel_columns(piv,n)
    h = len(K)
    V = {m: [sum(w*col[i] for i,w in row.items()) for col in K]
         for m,row in E.items()}

    polys = {}
    for k,terms in equations:
        if k == 2:
            continue
        C = [[0]*h for _ in range(degree+1)]
        for m,p in terms:
            for z,c in enumerate(p):
                for i,w in enumerate(V[m]):
                    C[z][i] += c*w
        if any(any(row) for row in C):
            polys.setdefault(tuple(map(tuple,C)),None)
    polys = list(polys)

    def evaluate(C,t):
        return [sum(c*t**j for j,c in enumerate(col)) for col in zip(*C)]
    def rank_at(t):
        piv, minor = {}, []
        for i,C in enumerate(polys):
            j = insert(piv,evaluate(C,t))
            if j is not None:
                minor.append((i,j))
                if len(minor) == h:
                    break
        return len(minor), minor

    r0,_ = rank_at(0)
    r1,minor = rank_at(1)
    best = max(r0,r1)
    witness = (1,minor) if r1 > r0 else None
    t = 2
    # Every (best+1)-minor has degree <= degree*(best+1).
    # More distinct exact zeros prove the upper bound over Q(q).
    while best < h and t <= degree*(best+1):
        r,minor = rank_at(t)
        if r > best:
            best, witness = r, (t,minor)
        t += 1
    if witness:
        import sympy as sp
        u,minor = witness
        minor = minor[:r0+1]
        A = sp.Matrix([[evaluate(polys[i],u)[j] for _,j in minor] for i,_ in minor])
        print("jump minor: q, (row,col) pairs, determinant =",u,minor,A.det(method="domain-ge"),flush=True)
    print(kind,flip,"boundary",n,"after order 2",h,"higher ranks 0,1,formal",
          (r0,r1,best),"evaluation range",(0,t-1),flush=True)
    return n,h-r0,h-r1,h-best

for d in (5,6):
    M,eq,degree = system(d)
    boundary = sum(sum(m[-1]) == 1 for m in M)
    print("bidegree",(d,d),"monomials",len(M),"boundary",boundary,
          "equations by order",[sum(k == j for k,_ in eq) for j in (2,4,6,8)],flush=True)
    total = [0]*4
    for kind in ("sym","alt","std"):
        for flip in (1,-1):
            z = block(M,eq,degree,kind,flip)
            for i,v in enumerate(z):
                total[i] += (2 if kind == "std" else 1)*v
    assert total[0] == boundary
    print("RESULT",(d,d),"nullities [0,1,formal]",total[1:],
          "reduced ranks",[boundary-v for v in total[1:]],flush=True)
```
