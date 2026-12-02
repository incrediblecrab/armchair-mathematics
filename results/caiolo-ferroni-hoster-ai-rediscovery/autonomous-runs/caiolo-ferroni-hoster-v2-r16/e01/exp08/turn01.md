```python
from collections import Counter
from functools import cache
from math import comb, factorial, gcd, prod

blocks = [(i, k+1-i) for k in range(1, 7) for i in range(1, k+1)]
def types(left=6, start=0, prefix=()):
    yield prefix
    for n in range(start, len(blocks)):
        i, j = blocks[n]
        if i+j-1 > left:
            break
        yield from types(left-i-j+1, n, prefix+((i,j),))
P = sorted(types(), key=lambda p: sum(i+j-1 for i,j in p))
rank = {p:sum(i+j-1 for i,j in p) for p in P}
support = {p:(sum(i for i,j in p),sum(j for i,j in p)) for p in P}
def ways(p):
    I,J = support[p]
    den = prod(factorial(i)*factorial(j) for i,j in p)*prod(factorial(m) for m in Counter(p).values())
    q,r = divmod(factorial(I)*factorial(J),den)
    assert r == 0
    return q
ways = {p:ways(p) for p in P}

@cache
def split(i,j):
    return {p:comb(i,I)*comb(j,J)*ways[p] for p,(I,J) in support.items() if I<=i and J<=j}
@cache
def refinements(p):
    if not p:
        return {():1}
    out = Counter()
    for u,n in refinements(p[:-1]).items():
        for v,m in split(*p[-1]).items():
            out[tuple(sorted(u+v,key=lambda z:(sum(z),z)))] += n*m
    return out

# Flags include the fixed terminal proper flat; the bottom has empty mask.
flags = {():{0:1}}
for p in P[1:]:
    h = Counter()
    bit = 1 << (rank[p]-1)
    assert refinements(p)[p] == 1
    for q,n in refinements(p).items():
        if q != p:
            assert rank[q] < rank[p]
            for mask,m in flags[q].items():
                h[mask|bit] += n*m
    flags[p] = h

W = [[0]*64 for _ in range(4)]
for s in range(32):
    if s & (s<<1):
        continue
    c = 63^s
    for t in range(64):
        if (t&c)==t:
            W[s.bit_count()][t] += (-1)**((c^t).bit_count())

# N[d][I,J] multiplies binom(a,I)*binom(b,J) in gamma_d.
N = [Counter() for _ in range(4)]
for p,h in flags.items():
    for d in range(4):
        N[d][support[p]] += ways[p]*sum(m*W[d][t] for t,m in h.items())
assert all(n[i,j]==n[j,i] for n in N for i in range(7) for j in range(7))
def gamma(a,b):
    return tuple(sum(v*comb(a,i)*comb(b,j) for (i,j),v in n.items()) for n in N)
def disc(g):
    D,C,B,A = g
    return B*B*C*C-4*A*C**3-4*B**3*D-27*A*A*D*D+18*A*B*C*D

print("types by rank:",sorted(Counter(rank.values()).items()))
print("Newton coefficients: (I,J), (g0,g1,g2,g3)")
for i in range(7):
    for j in range(i,7):
        row = tuple(n[i,j] for n in N)
        if any(row):
            print((i,j),row)
for a,b in [(4,4),(4,5),(4,40),(6,6),(10,100)]:
    g = gamma(a,b)
    print("sample", (a,b),g,disc(g))

# Convert a polynomial of bidegree <=(24,24) from its grid values to
# shifted power coefficients. Use integer scaling (24!)^2 throughout.
def differences(v):
    out=[]
    while v:
        out.append(v[0])
        v=[y-x for x,y in zip(v,v[1:])]
    return out
dmax=24
fac=factorial(dmax)
basis=[]
f=[1]
for k in range(dmax+1):
    basis.append([z*(fac//factorial(k)) for z in f]+[0]*(dmax-k))
    f=[(f[i-1] if i else 0)-k*(f[i] if i<len(f) else 0) for i in range(len(f)+1)]
def transform(row):
    c=differences(row)
    return [sum(c[k]*basis[k][i] for k in range(i,dmax+1)) for i in range(dmax+1)]
def certificate(base):
    grid=[[disc(gamma(a,b)) for b in range(base,base+25)] for a in range(base,base+25)]
    M=list(zip(*(transform(list(col)) for col in zip(*(transform(row) for row in grid)))))
    assert M[0][0]==fac**2*grid[0][0]
    assert sum(map(sum,M))==fac**2*grid[1][1]
    content=gcd(*(z for row in M for z in row))
    neg=[(i,j) for i,row in enumerate(M) for j,z in enumerate(row) if z<0]
    nz=[z//content for row in M for z in row if z]
    print("shift",base,"nonzero",len(nz),"negatives",len(neg),neg[:12],
          "min primitive coefficient",min(nz),"constant positive",M[0][0]>0)
    return not neg and M[0][0]>0
for base in (4,5,6,8,12,24):
    if certificate(base):
        break
```
