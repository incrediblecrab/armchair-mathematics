```python
from math import comb, factorial
from fractions import Fraction
from itertools import combinations
from functools import lru_cache
import sympy as sp

def gamma(d, h, offset, q, m):
    r = d + h
    @lru_cache(None)
    def gauss(n, k):
        if k == 0 or k == n:
            return 1
        return gauss(n-1, k-1) + q**k * gauss(n-1, k)
    levels = [[] for _ in range(r+1)]
    for u,j in ([(u,j) for u in range(d) for j in range(min(m,d-1-u)+1)] + [(d,0)]):
        for t in range(h+1):
            levels[u+j+t].append((u,j,t))
    def weight(A,B):
        u,j,t = A
        v,k,b = B
        if b < t or (v != d and (v < u or k < j)):
            return 0
        g = 1 if v == d else gauss(d-u,v-u)*comb(m-j,k-j)
        return g if b == h else g*comb(q+offset-t,b-t)
    edges = {(a,b): [[(i,w) for i,A in enumerate(levels[a]) if (w:=weight(A,B))]
                      for B in levels[b]] for b in range(1,r) for a in range(b)}
    dp, f = [[1]], [1]
    full = (1 << (r-1))-1
    for mask in range(1,full+1):
        b = mask.bit_length()
        prev = mask ^ (1 << (b-1))
        v = dp[prev]
        row = [sum(w*v[i] for i,w in inc) for inc in edges[prev.bit_length(),b]]
        dp.append(row)
        f.append(sum(row))
    for k in range(r-1):
        bit = 1 << k
        for mask in range(full+1):
            if mask & bit:
                f[mask] -= f[mask ^ bit]
    g = [0]*((r-1)//2+1)
    for S in range(1 << (r-2)):
        if not (S & (S << 1)):
            g[S.bit_count()] += f[full ^ S]
    return g

def diffs(v):
    out = []
    while v:
        out.append(v[0])
        v = [b-a for a,b in zip(v,v[1:])]
    return out

def mixed(table):
    rows = [diffs(row) for row in table]
    return [list(col) for col in zip(*(diffs(list(col)) for col in zip(*rows)))]

def minor(g,k):
    n = len(g)-1
    a,b,c = g[-1:-4:-1]
    if k == 2:
        return (n-1)*b*b-2*n*a*c
    d = g[-4]
    e = g[-5] if n == 4 else 0
    if k == 3:
        p1 = -b
        p2 = b*b-2*a*c
        p3 = -b*p2-a*c*p1-3*a*a*d
        p4 = -b*p3-a*c*p2-a*a*d*p1-4*a**3*e
        num = n*(p2*p4-p3*p3)-p1*(p1*p4-p3*p2)+p2*(p1*p3-p2*p2)
        assert num % (a*a) == 0
        return num//(a*a)
    I = 12*a*e-3*b*d+c*c
    J = 72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
    return (4*I**3-J**2)//27

C,Z = sp.symbols("C Z")
for d,h,offset in [(7,2,1),(3,4,4)]:
    D, B, n = comb(d,2)+h-1, d-1, (d+h-1)//2
    raw = [[gamma(d,h,offset,3+i,j) for j in range(B+1)] for i in range(D+1)]
    T = [mixed([[v[k] for v in row] for row in raw]) for k in range(n+1)]
    assert raw[0][0][0] == 3**comb(d,2)*comb(3+offset-1,h-1)
    def evaluate(q,m):
        X = [comb(q-3,i) for i in range(D+1)]
        Y = [comb(m,j) for j in range(B+1)]
        return [sum(x*sum(y*t for y,t in zip(Y,row)) for x,row in zip(X,A)) for A in T]
    for q,m in [(3,3),(5,25),(31,31),(49,2401)]:
        g = evaluate(q,m)
        assert g == gamma(d,h,offset,q,m)
        print("rank,q,m,gamma,negative roots:",d+h,q,m,g,
              sp.Poly.from_list(g[::-1],Z).count_roots(-sp.oo,0),flush=True)

    for s in (1,2):
        lead,deg = [],[]
        for A in T:
            v = max(i+s*j for i,row in enumerate(A) for j,t in enumerate(row) if t)
            deg.append(v)
            lead.append(sum(sp.Rational(t,factorial(i)*factorial(j))*C**j
                            for i,row in enumerate(A) for j,t in enumerate(row)
                            if i+s*j == v and t))
        print("rank,m=C*q^s,s,degrees:",d+h,s,deg)
        slopes = sorted({Fraction(deg[i]-deg[j],j-i) for i,j in combinations(range(n+1),2)})
        for v in slopes:
            L = [deg[k]+v*k for k in range(n+1)]
            ids = [k for k,t in enumerate(L) if t == max(L)]
            if len(ids) < 2:
                continue
            P = sp.factor(sum(lead[k]*Z**(k-ids[0]) for k in ids))
            print("  root scale q^",v,"edge",ids,"polynomial",P,
                  "discriminant",sp.factor(sp.discriminant(P,Z)),flush=True)

    K = 2*n-2
    grid = [[evaluate(3+i,j) for j in range(K*B+1)] for i in range(K*D+1)]
    for k in range(2,n+1):
        v = 2*k-2
        table = [[minor(g,k) for g in row[:v*B+1]] for row in grid[:v*D+1]]
        A = mixed(table)
        neg = [(i,j) for i,row in enumerate(A) for j,t in enumerate(row) if t<0]
        zeros = sum(t == 0 for row in A for t in row)
        print("rank,k,Newton rectangle,negative,zero,constant,first negative indices:",
              d+h,k,(len(A),len(A[0])),len(neg),zeros,A[0][0],neg[:10],flush=True)
        for i,row in enumerate(table):
            for j,t in enumerate(row):
                if t <= 0:
                    g = grid[i][j]
                    q = 3+i
                    if len(sp.factorint(q)) == 1:
                        print("inspect",q,j,g,sp.Poly.from_list(g[::-1],Z).intervals(),flush=True)
                        break
            else:
                continue
            break
```
