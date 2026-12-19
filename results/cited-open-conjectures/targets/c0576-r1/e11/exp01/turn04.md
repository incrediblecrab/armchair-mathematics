```python
from itertools import combinations, product
import sympy as S

# Tall plane of height h=a-gap. Opposite pairs of exterior-direction
# edges have the same inner direction i. Write G_e=z_i+k_e.
edges = list(combinations(range(4), 2))
color = [(j ^ l)-1 for j,l in edges]
pairs = [[e for e in range(6) if color[e] == i] for i in range(3)]
def C2(x): return x*(x-1)//2
def C3(x): return x*(x-1)*(x-2)//6
def c2(x): return x*(x-1)/2
def c3(x): return x*(x-1)*(x-2)/6

# Check the complete reduced Euler polynomial symbolically, including
# the outer-line term. The small-side line heights are <=1 and its
# plane height <=2, so every small-side Euler contribution is zero.
a = S.symbols("a")
z = S.symbols("z0:3")
def check_gap(gap):
    h = a-gap
    types = set()
    seen = 0
    for o in product(range(gap+1), repeat=4):
        if sum(o) > gap: continue
        low = [o[j]+o[l] for j,l in edges]
        opts = [[(i,j) for i in range(low[e],gap+1)
                 for j in range(low[f],gap+1-i)] for e,f in pairs]
        for triple in product(*opts):
            k = [0]*6
            for (e,f),(i,j) in zip(pairs,triple):
                k[e],k[f] = i,j
            marks = tuple(sum(t==2 for t in pair) for pair in triple)
            out = int(2 in o)
            G = [z[i]+k[e] for e,i in enumerate(color)]
            unpaired = c3(a-1)-c3(h)-2*sum(map(c3,G))
            for i,(e,f) in enumerate(pairs):
                d = a+2*z[i]-h-G[e]-G[f]
                unpaired += 2*((1-d)*c2(z[i])+2*c3(z[i]))
            for v in range(4):
                d = a+2*o[v]-sum(G[e] for e,edge in enumerate(edges) if v in edge)
                unpaired += 4*((1-d)*C2(o[v])+2*C3(o[v]))
            reduced = (0 if gap == 1 else c2(h)-sum(
                z[i]*(z[i]-1+2*marks[i]) for i in range(3))
                +4*out*(1-h+sum(z)))
            assert S.expand(unpaired-reduced)==0
            assert not out or marks==(1,1,1)
            types.add((marks,out))
            seen += 1
    print("gap, residual patterns, reduced polynomial types:",gap,seen,len(types))
    return sorted(types)
check_gap(1)
types = check_gap(2)

# For all a>=13: h=2m+e, m>=6 (e=0) or m>=5 (e=1).
# The residual search needs only 0<=z_i<=m-marks[i], sum z<=h:
# h>=2*z_i and G_e<=floor(a/2) give these upper bounds.
# The reduced score is concave in z. Box vertices below the sum
# cap have at most two upper coordinates; on the clipping plane
# two coordinates can be put at their upper bounds (including ties).
def vertex_values(m,e,n,out):
    h = 2*m+e
    upper = [m-v for v in n]
    assert sum(upper)>h
    assert all(upper[i]+upper[j]<=h for i,j in combinations(range(3),2))
    vertices = [tuple(upper[i]*bits[i] for i in range(3))
                for bits in product(range(2),repeat=3) if sum(bits)<=2]
    for i in range(3):
        v = upper.copy()
        v[i] = h-sum(v[j] for j in range(3) if j!=i)
        vertices.append(tuple(v))
    assert all(sum(v)<=h and all(0<=x<=u for x,u in zip(v,upper)) for v in vertices)
    return [C2(h)-sum(x*(x-1+2*b) for x,b in zip(v,n))+4*out*(1-h+sum(v))
            for v in vertices]
for e,m0 in ((0,6),(1,5)):
    for out in (0,1):
        certificates = []
        for n,b in types:
            if b!=out: continue
            rows = [vertex_values(m0+j,e,n,out) for j in range(3)]
            for f0,f1,f2 in zip(*rows):
                certificates.append((f0,f1-f0,f2-2*f1+f0))
        lower = tuple(map(min,zip(*certificates)))
        # Every vertex is affine in m; f(m0+t) is exactly
        # f0+(f1-f0)*t+(f2-2*f1+f0)*binom(t,2).
        assert min(lower)>=0
        print("parity, outer2, vertex polynomials, coefficient minima:",
              e,out,len(certificates),lower)

print("Gap 1: P identically zero. Gap 2: certified P>=0 for every a>=13.")
```
