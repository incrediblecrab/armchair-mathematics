```python
from collections import Counter
from functools import cache, lru_cache
from itertools import product
from math import comb, gcd
from fractions import Fraction
from time import monotonic

start = monotonic()
qs = (2, 3, 4, 8)

def canon(parts):
    return tuple(sorted((n, u) for n, u in parts if n))

@cache
def rank(S):
    return sum(n for n, u in S)

# Mixed connected blocks: every nonsingleton must meet at least two parts.
@cache
def mixed(s):
    if not s:
        return (1,)
    N = sum(s)
    out = [0] * (N // 2 + 1)
    if len(s) == 1:
        return tuple(out)
    avail = (s[0] - 1,) + s[1:]
    for a in product(*(range(v + 1) for v in avail)):
        if not any(a[1:]):
            continue
        w = 1
        for v, i in zip(avail, a):
            w *= comb(v, i)
        rem = tuple(sorted(v-i for v, i in zip(avail, a) if v > i))
        for b, c in enumerate(mixed(rem)):
            if c:
                out[b+1] += w*c
    return tuple(out)

# Choose the vertices that will remain singleton blocks.
@lru_cache(maxsize=256)
def splits(S):
    if not S:
        return (((), (), 1),)
    n, u = S[-1]
    out = Counter()
    for R, T, c in splits(S[:-1]):
        for a in range(u+1):
            for b in range(n-u+1):
                k = a+b
                R1 = tuple(sorted(R+(n-k,))) if k<n else R
                T1 = canon(T+((k,a),)) if k else T
                out[R1,T1] += c*comb(u,a)*comb(n-u,b)
    return tuple((R,T,c) for (R,T),c in out.items())

@cache
def nozero(S):
    out = Counter()
    for R, T, w in splits(S):
        for b, c in enumerate(mixed(R)):
            if c:
                out[canon(T+((1,1),)*b)] += w*c
    assert out.pop(S) == 1
    return tuple(out.items())

# Z meeting at least two parts makes every surviving vertex marked.
@cache
def zero_many(s):
    D = {((),0): 1}
    for n in s:
        A = Counter()
        for (t,h), w in D.items():
            for z in range(n+1):
                v = n-z
                A[tuple(sorted(t+(v,))) if v else t, min(2,h+(z>0))] += w*comb(n,z)
        D = A
    return tuple((tuple((v,v) for v in t),w) for (t,h),w in D.items() if h==2)

@cache
def nonempty_zero(S):
    A = Counter(dict(zero_many(tuple(n for n,u in S))))
    for i,(n,u) in enumerate(S):
        outside = tuple((v,v) for k,(v,_) in enumerate(S) if k!=i)
        for z in range(1,u+1):
            A[canon(outside+((n-z,u-z),))] += comb(u,z)
    return tuple(A.items())

@cache
def proper(S,q):
    n = rank(S)
    sums = [[0]*max(k,1) for k in range(n)]
    for T,c in nozero(S):
        k = rank(T)
        w = c*q**(n-k)
        for i,v in enumerate(H(T,q)):
            sums[k][i] += w*v
    return tuple(map(tuple,sums))

@cache
def H(S,q):
    if not S:
        return (1,)
    n = rank(S)
    A = list(map(list,proper(S,q)))
    for T,c in nonempty_zero(S):
        for k,row in enumerate(proper(T,q)+(H(T,q),)):
            for i,v in enumerate(row):
                A[k][i] += c*v
    out = [0]*n+[(-1)**n]
    for k,row in enumerate(A):
        j = n-k
        sign = (-1)**(j+1)
        for i,v in enumerate(row):
            for e in range(j+1):
                out[i+e] += sign*v
    assert out.pop()==0 and out==out[::-1] and min(out)>0, (S,q,out)
    return tuple(out)

# Independent constant-term check: nonzero coordinates use q-orbits,
# disjoint between parts. Zeros in a complement coloring can occur
# only on unmarked vertices of a single part.
@cache
def stir(n,k):
    if not n:
        return int(k==0)
    if k<=0 or k>n:
        return 0
    return k*stir(n-1,k)+stir(n-1,k-1)

@cache
def color0(s,q):
    p = [1]
    for n in s:
        t = [0]*(len(p)+n)
        for i,a in enumerate(p):
            for k in range(1,n+1):
                t[i+k] += a*stir(n,k)
        p = t
    N = sum(s)
    f = 1
    val = 0
    for k,a in enumerate(p):
        val += a*q**(N-k)*f
        f *= -(1+k*q)
    return val

def mobius_abs(S,q):
    s = tuple(n for n,u in S)
    v = color0(s,q)
    for i,(n,u) in enumerate(S):
        for z in range(1,n-u+1):
            rem = tuple(sorted(k for k in s[:i]+(n-z,)+s[i+1:] if k))
            v += comb(n-u,z)*color0(rem,q)
    return (-1)**sum(s)*v

def gamma(h):
    a = list(h)
    D = len(h)-1
    g = []
    for i in range(D//2+1):
        v = a[i]
        g.append(v)
        for j in range(D-2*i+1):
            a[i+j] -= v*comb(D-2*i,j)
    assert not any(a)
    while g and not g[-1]:
        g.pop()
    return tuple(g)

def primitive(a):
    while a and not a[-1]:
        a.pop()
    if a:
        d = gcd(*a)
        a = [v//d for v in a]
    return a

def variations(s):
    a = [v>0 for v in s if v]
    return sum(i!=j for i,j in zip(a,a[1:]))

def sturm(g):
    a = primitive(list(g))
    b = primitive([i*a[i] for i in range(1,len(a))])
    chain = [a]
    while b:
        chain.append(b)
        r = a[:]
        d = abs(b[-1])
        while len(r)>=len(b):
            shift = len(r)-len(b)
            c = r[-1]*(1 if b[-1]>0 else -1)
            r = [d*v for v in r]
            for i,v in enumerate(b):
                r[shift+i] -= c*v
            r = primitive(r)
        a,b = b,[-v for v in r]
    if len(chain[-1])>1:
        from sympy import Poly, symbols
        x = symbols('x')
        sf = Poly.from_list(list(reversed(g)),x).sqf_part()
        return sturm(tuple(map(int,reversed(sf.all_coeffs()))))
    return (len(chain[0])-1,
            variations([p[-1]*(-1)**(len(p)-1) for p in chain]),
            variations([p[0] for p in chain]))

def sample(n):
    k = n//3
    shapes = [(1,n-1),(2,n-2),(n//2,n-n//2),(1,1,n-2),
              (k,k,n-2*k),(1,2,3,n-6),(2,)*(n//2)+(1,)*(n%2),(1,)*n]
    out = set()
    for s in shapes:
        choices = [(0,)*len(s),s,tuple(v//2 for v in s),
                   tuple(v if i%2 else 0 for i,v in enumerate(s)),
                   tuple(int(i==len(s)-1) for i in range(len(s))),
                   tuple((2*i+1)%(v+1) for i,v in enumerate(s))]
        out.update(canon(zip(s,u)) for u in choices)
    if n==9:
        out.add(((2,1),(3,2),(4,0)))
    return sorted(out)

def allstates(n,lo=(1,0)):
    if n==0:
        yield ()
    for v in range(lo[0],n+1):
        for u in range(v+1):
            if (v,u)>=lo:
                for t in allstates(n-v,(v,u)):
                    yield ((v,u),)+t

seen = {}
stats = Counter()
def test(S):
    for q in qs:
        if (S,q) in seen:
            continue
        h = H(S,q)
        assert h[0]==mobius_abs(S,q), (S,q,h[0],mobius_abs(S,q))
        g = gamma(h)
        d,a,b = sturm(g)
        if a-b != d:
            print("DEFICIT",S,q,"H",h,"gamma",g,"squarefree degree,V(-inf),V(0)",(d,a,b),flush=True)
            raise SystemExit
        seen[S,q] = g
        stats[rank(S),len(g)-1,d,a,b] += 1

for n in range(9,13):
    for S in sample(n):
        test(S)
    print("sample",n,"states",len(sample(n)),"seconds",round(monotonic()-start,1),flush=True)
print("witness rank 9 parts/marks ((2,1),(3,2),(4,0))",
      [(q,seen[((2,1),(3,2),(4,0)),q]) for q in qs],flush=True)

for n in range(9,13):
    complete = True
    for S in allstates(n):
        if len(S)<2:
            continue
        if monotonic()-start>215:
            complete = False
            break
        test(S)
    print("sweep",n,"exhaustive",complete,"instances",
          sum(rank(S)==n for S,q in seen),flush=True)
    if not complete:
        break

def evalneg(g,f):
    a,b = -f.numerator,f.denominator
    res,powb = g[-1],1
    for c in reversed(g[:-1]):
        powb *= b
        res = res*a+c*powb
    return res

grid = sorted({Fraction(j,4)*Fraction(2)**e for e in range(-16,9) for j in range(4,8)})
for n in range(9,13):
    gs = set(g for (S,q),g in seen.items() if rank(S)==n)
    d = (n-1)//2
    nodes = []
    for f in grid:
        sign = (-1)**(len(nodes)+1)
        if all(sign*evalneg(g,f)>0 for g in gs):
            nodes.append(f)
            if len(nodes)==d-1:
                break
    print("rank",n,"distinct gamma",len(gs),"common internal nodes starting at zero",
          [str(-v) for v in nodes],"target",d-1,flush=True)
print("counts by (rank,gamma degree,squarefree degree,V(-inf),V(0))",sorted(stats.items()))
```
