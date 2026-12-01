```python
from math import comb
from fractions import Fraction
from itertools import groupby

def one_line_gamma(n, s):
    m, r = n-s, n-3
    def primal(i, j):
        return min(3, i+j) if j else min(2, i)

    # A dual flat is the complement of a cyclic primal set.
    ranks = {}
    for i in range(s+1):
        for j in range(m+1):
            q = primal(i, j)
            if (i and primal(i-1,j) != q) or (j and primal(i,j-1) != q):
                continue
            ranks[s-i,m-j] = n-i-j-3+q

    # Count chains strictly between the bottom and a fixed flat, by rank mask.
    flags = {}
    for a,b in sorted(ranks, key=ranks.get):
        f = {0:1}
        for (i,j), prior in flags.items():
            k = ranks[i,j]
            if not k or i>a or j>b:
                continue
            bit = 1 << (k-1)
            w = comb(a,i)*comb(b,j)
            for mask,v in prior.items():
                key = mask | bit
                f[key] = f.get(key,0) + w*v
        flags[a,b] = f
    full = (1 << (r-1))-1
    beta = [flags[s,m].get(k,0) for k in range(full+1)]
    for j in range(r-1):
        bit = 1 << j
        for k in range(full+1):
            if k & bit:
                beta[k] -= beta[k^bit]
    assert min(beta) >= 0
    g = [0]*((r-1)//2+1)
    for k in range(1 << (r-2)):
        if not (k & (k<<1)):
            g[k.bit_count()] += beta[full^k]
    return tuple(g)

def evaluate_scaled(g, cut):
    a,b = cut.numerator,cut.denominator
    d = len(g)-1
    return sum(v*a**i*b**(d-i) for i,v in enumerate(g))

tables = {}
for n in range(10,15):
    tab = tables[n] = {s:one_line_gamma(n,s) for s in [0,*range(3,n)]}
    base = tab[0]
    N, d = comb(n,2), len(base)-1

    # Vertices of the entire real pair-budget simplex, including nonintegral histograms.
    vertices = [(0,1,base)]
    for s in range(3,n):
        c = comb(s,2)
        vertices.append((s,c,tuple(c*u+N*(v-u) for u,v in zip(base,tab[s]))))
    assert all(min(p)>0 for _,_,p in vertices)
    good = []
    for k in range(-32,17):
        cut = -Fraction(2)**k
        vals = [evaluate_scaled(p,cut) for _,_,p in vertices]
        if min(vals)>0 or max(vals)<0:
            clearance = min(Fraction(abs(v),evaluate_scaled(p,-cut))
                            for (_,_,p),v in zip(vertices,vals))
            good.append((1 if vals[0]>0 else -1, cut, clearance))
    blocks = [(sgn,list(b)) for sgn,b in groupby(good,key=lambda z:z[0])]
    print("n",n,"common sign blocks", [sgn for sgn,_ in blocks])
    if len(blocks) == d+1:
        cuts = [max(b,key=lambda z:z[2])[1] for _,b in blocks[1:-1]]
        points = [Fraction(0),*cuts]
        mins = [min(Fraction((-1)**i*evaluate_scaled(p,x),c)
                    for _,c,p in vertices) for i,x in enumerate(points)]
        mins.append(min(Fraction(p[-1],c) for _,c,p in vertices))
        assert min(mins)>0
        print("cuts from 0 to -infinity:",*[str(x) for x in cuts])
        print("min signed vertex values (cleared cut denominator^d), then min leading:",
              *map(str,mins))
    else:
        print("available exact sign grid:",[(a,str(b)) for a,b,_ in good])
    print("flag-h uniform/near-pencil:",base,tab[n-1],flush=True)

# Check the affine prediction against a labeled mixed-line example without orbit compression.
n = 10
lines = [(0,1,2,3,4),(0,5,6,7),(1,5,8),(2,6,9)]
L = [sum(1<<i for i in line) for line in lines]
assert all((a&b).bit_count()<=1 for i,a in enumerate(L) for b in L[:i])
E = (1<<n)-1
r = n-3
def primal(A):
    if A.bit_count()<3:
        return A.bit_count()
    return 2 if any((A&B)==A for B in L) else 3

rank = [F.bit_count()-3+primal(E^F) for F in range(E+1)]
aug = {}
for F,k in enumerate(rank):
    if any(not (F>>i)&1 and rank[F|(1<<i)]==k for i in range(n)):
        continue
    p = [int(k==0)]+[0]*k
    if F:
        B = (F-1)&F
        while True:
            if B in aug:
                gap = k-rank[B]
                w = (-1)**(gap+1)
                for i,v in enumerate(aug[B]):
                    for j in range(gap+1):
                        p[i+j] += w*v
            if not B:
                break
            B = (B-1)&F
    aug[F] = p

H = [0]*(r+1)
for F,p in aug.items():
    gap = r-rank[F]
    for i,v in enumerate(p):
        H[i+gap] += (-1)**gap*v
tab = tables[n]
g = tuple(u+sum(tab[len(line)][i]-u for line in lines) for i,u in enumerate(tab[0]))
pred = [0]*(r+1)
for i,v in enumerate(g):
    for j in range(r-2*i):
        pred[i+j] += v*comb(r-1-2*i,j)
assert H == pred and H[-1] == 0
print("mixed-line direct check:",lines,"flats",len(aug),"G ascending",g,"H* ascending",H[:-1])
```
