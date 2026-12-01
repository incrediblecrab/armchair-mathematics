```python
from itertools import combinations
import sympy as sp

# Independent unit-weight check: enumerate edge subsets, form the flat lattice,
# then invert the reduced, sign-twisted reversed characteristic kernel.
def from_definitions(links):
    edges = [(i,i) for i in range(6)] + links
    N = 1 << len(edges)
    rank = [0]*N
    for s in range(1,N):
        parent = list(range(6))
        def root(i):
            while parent[i] != i:
                i = parent[i]
            return i
        bits = s
        while bits:
            b = bits & -bits
            u,v = edges[b.bit_length()-1]
            parent[root(u)] = root(v)
            bits -= b
        vertices = [0]*6
        counts = [0]*6
        for i in range(6):
            vertices[root(i)] += 1
        bits = s
        while bits:
            b = bits & -bits
            counts[root(edges[b.bit_length()-1][0])] += 1
            bits -= b
        rank[s] = sum(map(min,vertices,counts))

    def is_flat(s):
        missing = (N-1)^s
        while missing:
            b = missing & -missing
            if rank[s|b] == rank[s]:
                return False
            missing -= b
        return True
    flats = sorted(filter(is_flat,range(N)),key=lambda s:(rank[s],s))
    up = [[] for _ in flats]
    down = [[] for _ in flats]
    for j,t in enumerate(flats):
        for i in range(j):
            if flats[i] & t == flats[i]:
                up[i].append(j)
                down[j].append(i)
    R = [rank[s] for s in flats]
    H = {len(R)-1:(1,)}
    for i in reversed(range(len(R)-1)):
        mu = {i:1}
        h = [0]*(6-R[i])
        for j in up[i]:
            d = R[j]-R[i]
            p = [0]*(d+1)
            for k in down[j]:
                if k in mu:
                    p[R[k]-R[i]] += mu[k]
            p[d] = mu[j] = -sum(p)
            acc = 0
            for z in range(d):
                acc -= p[z]
                for e,c in enumerate(H[j]):
                    h[z+e] += (-1)**d * acc*c
        H[i] = tuple(h)
    return [R.count(j) for j in range(7)], H[0]

unit_edges = [
    [(i,j) for i in range(2) for j in range(2,6)],
    [(i,(i+1)%6) for i in range(6)] + [(i,i+3) for i in range(3)]
]
tables = [
    [
        [189,324,324,198,504,198,52,264,264,52,5,56,102,56,5,0,4,12,12,4,0],
        [4894,8180,8180,4998,12544,4998,1328,6624,6624,1328,130,1428,2598,1428,130,0,104,312,312,104,0],
        [8264,13508,13508,8220,20440,8220,2184,10812,10812,2184,215,2340,4266,2340,215,0,172,516,516,172,0],
    ], [
        [328,402,804,156,888,756,19,300,705,338,0,30,186,234,72,0,0,12,36,27,6],
        [8206,9903,19806,3756,22032,18528,444,7428,17706,8316,0,738,4740,5958,1803,0,0,312,936,702,156],
        [13534,16089,32178,5997,35814,29901,695,12030,28869,13420,0,1188,7776,9756,2934,0,0,516,1548,1161,258],
    ]
]
m,n = sp.symbols("m n")
ij = [(i,d-i) for d in range(6) for i in range(d+1)]
for name,edges,T in zip(["K24","cycle_matching"],unit_edges,tables):
    counts,h = from_definitions(edges)
    a,b,c = (row[0] for row in T)
    assert h == (a,5*a+b,10*a+3*b+c,10*a+3*b+c,5*a+b,a)
    print(name,"direct flat counts by rank:",counts,"direct H:",h)
    # A shorter sign certificate than the degree-10 discriminant:
    # Q = -9 gamma(-1/3), in the ORIGINAL multiplicities.
    Q = sp.Poly(sum((3*B-9*A-C)*(m-1)**i*(n-1)**j
                    for (i,j),A,B,C in zip(ij,*T)),m,n)
    rows = [[Q.coeff_monomial((i,d-i)) for i in range(d+1)] for d in range(6)]
    print("Q=3b-9a-c, rows in m^i n^(d-i), i=0..d:",rows)
    print("Q(1,1) =",Q.eval({m:1,n:1}),"minimum nonzero coefficient =",min(Q.coeffs()))
```
