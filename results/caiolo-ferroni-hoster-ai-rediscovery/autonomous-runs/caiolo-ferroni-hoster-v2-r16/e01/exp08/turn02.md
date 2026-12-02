```python
from collections import Counter
from functools import cache
from math import comb

@cache
def rank(p):
    return sum(i+j-1 for i,j in p)

# Count connected partitions of rank <=6 by choosing the block of a fixed
# left vertex. All unrecorded vertices are singletons.
@cache
def flats(a,b):
    if not a or not b:
        return {():1}
    out = Counter(flats(a-1,b))
    for i in range(1,min(6,a)+1):
        for j in range(1,min(7-i,b)+1):
            n = comb(a-1,i-1)*comb(b,j)
            for q,m in flats(a-i,b-j).items():
                if rank(q)+i+j-1 <= 6:
                    out[tuple(sorted(q+((i,j),)))] += n*m
    return out

@cache
def below(p):
    if not p:
        return {():1}
    out = Counter()
    for q,n in below(p[:-1]).items():
        for u,m in flats(*p[-1]).items():
            out[tuple(sorted(q+u))] += n*m
    return out

# Directly from the kernel: U_st=(-x)^d, V_st=(-1)^d,
# K=U^{-1}V, B=(V-xU)/(1-x), H*=B^{-1}U (incidence products).
# Thus B_st=(-1)^d [d+1]_x. Compute B^{-1} from the bottom up.
A = {():(1,)}
for p in sorted(flats(6,6), key=rank)[1:]:
    h = [0]*(rank(p)+1)
    for q,n in below(p).items():
        d = rank(p)-rank(q)
        if not d:
            assert p==q and n==1
            continue
        for k,c in enumerate(A[q]):
            for j in range(d+1):
                h[k+j] += (-1)**(d+1)*n*c
    A[p] = tuple(h)

def gamma(a,b):
    # Eliminating the top diagonal term from B^{-1}U leaves
    # (-1)^(d+1) [d]_x B^{-1}_{0q} for each proper flat q.
    h = [0]*7
    for q,n in flats(a,b).items():
        d = 7-rank(q)
        for k,c in enumerate(A[q]):
            for j in range(d):
                h[k+j] += (-1)**(d+1)*n*c
    g = []
    for k in range(4):
        g.append(h[k]-sum(v*comb(6-2*j,k-j) for j,v in enumerate(g)))
    assert all(h[k]==sum(v*comb(6-2*j,k-j) for j,v in enumerate(g)
                         if j<=k<=6-j) for k in range(7))
    return tuple(g)

def disc(g):
    d,c,b,a=g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def signs(g):
    d,c,b,a=g
    return (-d+5*c-25*b+125*a, d-c+b-a, -1000*d+100*c-10*b+a, d)

def newton(row):
    col=[]
    while row:
        col.append(row[0])
        row=[y-x for x,y in zip(row,row[1:])]
    return col

grid = [[gamma(4+i,4+j) for j in range(7)] for i in range(7)]
assert grid[0][0]==(675,29029,104414,25985)
print("K44 gamma, discriminant, oriented evaluations:", grid[0][0],
      disc(grid[0][0]), signs(grid[0][0]))
for s,name in enumerate(("-G(-5)","G(-1)","-1000G(-1/10)","G(0)")):
    rows=[newton([signs(g)[s] for g in row]) for row in grid]
    coeff=list(zip(*(newton(list(col)) for col in zip(*rows))))
    entries=[v for row in coeff for v in row]
    assert all(coeff[i][j]==coeff[j][i] for i in range(7) for j in range(7))
    print(name,"positive count",sum(v>0 for v in entries),
          "min",min(entries),"max",max(entries),"constant",coeff[0][0])
print("Rank <=6 means degree <=6 separately, so the 7x7 Newton grids are exact.")
```
