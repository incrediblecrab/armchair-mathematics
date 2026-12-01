```python
from functools import cache
from math import comb, gcd, prod
from fractions import Fraction
from collections import Counter

@cache
def S(n, h):
    if n == 0:
        return int(h == 0)
    if not 1 <= h <= n:
        return 0
    return h*S(n-1, h) + S(n-1, h-1)

def gamma(H):
    d = len(H)-1
    a = H[:]
    g = []
    for i in range(d//2+1):
        g.append(a[i])
        for j in range(d-2*i+1):
            a[i+j] -= g[-1]*comb(d-2*i, j)
    assert not any(a)
    return g

def endpoints(q, N):
    # K H* = Z follows from 4.6-4.7, with K_j=(-1)^j[1+...+x^j],
    # Z_j=(-x)^j. U is the full endpoint; D is its loss per omitted mark.
    U, D = [[1], [1]], [[0], [0]]
    out = {}
    for n in range(2, N+1):
        u, v = [0]*n+[(-1)**n], [0]*(n+1)
        for h in range(n):
            j = n-h
            count = sum(comb(n,z)*S(n-z,h)*q**(j-z) for z in range(j+1))
            lost_zero = S(n-1,h)*q**(j-1)
            # If Z is empty, precisely the unmarked singleton blocks cannot vanish alone.
            lost_mark = S(n-1,h-1)*q**j if h else 0
            sign = (-1)**(j+1)
            for i, (a,b) in enumerate(zip(U[h],D[h])):
                A = sign*count*a
                B = sign*(lost_zero*a + lost_mark*b)
                for l in range(i,i+j+1):
                    u[l] += A
                    v[l] += B
        assert u.pop() == v.pop() == 0
        U.append(u)
        D.append(v)
        empty = [a-n*b for a,b in zip(u,v)]
        assert u[0] == prod(1+i*q for i in range(n))
        assert empty[0] == (n-1)*(q-1)*prod(1+i*q for i in range(n-1))
        if (n,q) == (3,2):
            assert empty == [6,18,6]  # D3 is A3
        out[n] = (gamma(empty), gamma(u))
    return out

def primitive(a):
    while a and not a[-1]:
        a.pop()
    if not a:
        return []
    g = gcd(*a)
    return [v//g for v in a]

def sturm(p):
    seq = [primitive(p[:]), primitive([i*p[i] for i in range(1,len(p))])]
    while len(seq[-1]) > 1:
        a, b = seq[-2:]
        while len(a) >= len(b):
            shift = len(a)-len(b)
            L, M = abs(b[-1]), a[-1]*(1 if b[-1]>0 else -1)
            g = gcd(L,M)
            a = [v*(L//g) for v in a]
            for i,v in enumerate(b):
                a[i+shift] -= (M//g)*v
            a = primitive(a)
        if not a:
            break
        seq.append([-v for v in a])
    return seq

def squarefree_sturm(p):
    seq = sturm(p)
    b = seq[-1]
    if len(b) == 1:
        return len(p)-1, seq
    a = seq[0][:]
    quotient = [0]*(len(a)-len(b)+1)
    for shift in reversed(range(len(quotient))):
        c, rem = divmod(a[-1], b[-1])
        assert rem == 0
        quotient[shift] = c
        for i,v in enumerate(b):
            a[i+shift] -= c*v
        assert a.pop() == 0
    assert not any(a)
    return len(quotient)-1, sturm(quotient)

def variations(values):
    v = [a>0 for a in values if a]
    return sum(a != b for a,b in zip(v,v[1:]))

def value(p,t):
    n,d = t.numerator,t.denominator
    v,scale = p[-1],1
    for a in reversed(p[:-1]):
        scale *= d
        v = n*v + scale*a
    return v  # d^deg(p) times p(t)

def separators(polys):
    m = len(polys[0])-1
    for subdivisions in (1,2,4,8,16,32):
        chosen = []
        for e in range(-48,33):
            unit = Fraction(2)**e
            for j in range(subdivisions,2*subdivisions):
                t = -unit*j/subdivisions
                sign = (-1)**(len(chosen)+1)
                if all(sign*value(p,t)>0 for p in polys):
                    chosen.append(t)
                    if len(chosen) == m-1:
                        return chosen
    return None

qs = (2,3,4,8,32)
E = {q:endpoints(q,20) for q in qs}
counts, failures, pairmiss = Counter(), [], []
rankseps = {}
for r in range(7,21):
    allends = []
    for q in qs:
        A,B = E[q][r]
        allends.extend((A,B))
        assert all((b-a)%r == 0 for a,b in zip(A,B))
        for k in range(r+1):
            p = [a+k*((b-a)//r) for a,b in zip(A,B)]
            assert min(p)>0
            ds, seq = squarefree_sturm(p)
            vl = variations([f[-1]*(-1)**(len(f)-1) for f in seq])
            vr = variations([f[0] for f in seq])
            counts[(len(p)-1,ds,vl,vr)] += 1
            if vl-vr != ds:
                failures.append((r,q,k,p,ds,vl,vr))
        if separators((A,B)) is None:
            pairmiss.append((r,q))
    sep = separators(allends)
    rankseps[r] = sep
    print("rank",r,"shared separators across q:", None if sep is None else list(map(str,sep)))
print("Sturm (degree,square-free degree,V(-inf),V(0)):",sorted(counts.items()))
print("grid size:",sum(counts.values()),"failures:",failures[:4],"total:",len(failures))
print("pairs without a grid-found common interlacer:",pairmiss)
A,B = E[2][7]
sep = separators((A,B))
print("r=7 q=2 endpoint gamma:",A,B)
print("scaled separator evaluations:",[(str(t),value(A,t),value(B,t)) for t in (sep or [])])
```
