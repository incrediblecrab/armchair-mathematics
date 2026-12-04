```python
from collections import Counter
from functools import lru_cache
from math import isqrt
from random import Random
import networkx as nx
import sympy as S

# Test a reduction for unbounded widths: in a widest layer (width M),
# delete an unmarked vertex v if possible, otherwise any vertex v.
# All M vertices are adjacent to every u~v, and their degrees are >= d(v).
# Write c_u=M+t_u, 0<=t_u<=M. Group the neighbors u by side and mark:
# at most four groups. Every other neighbor of u sees its whole group,
# so has degree >= the group size g_u.
M, t, c = S.symbols("M t c", positive=True)
assert S.simplify((1+1/(2*(c-1)))**2-c/(c-1) - 1/(4*(c-1)**2)) == 0
assert S.expand(2*(M+t-1)-3*t - ((M-2)+(M-t))) == 0

# For w_u=1/sqrt(c_u), W=sum(w_u), weighted Cauchy gives
# (sum w_u sqrt(d/g_u))^2 <= d (sum w_u^2)(sum 1/g_u)
# <= 4 d W/sqrt(M) <= 4 sqrt(2) W^2.
# The two identities above give, for Delta=R(G)-R(G-v),
# 2 sqrt(d) Delta >= sum w_u [1-t_u/(c_u-1)*(sqrt(d/g_u)-1)]
# >= (5/3-4*2^(1/4)/3) W. Certify the simpler Delta >= W/(30 sqrt(d)).
assert S.Rational(6,5)**4 > 2
assert (5-4*S.Rational(6,5))/6 == S.Rational(1,30)
print("Symbolic deletion bound: Delta >= (1/30) * sum_{u~v} 1/sqrt(d_v*d_u)")

# Independent exact-interval check using edge-product counts before and
# after deletion; include partial joins and subdivisions on a positive-gain bridge.
def hist(L):
    H = Counter()
    types = []
    for i, (s,a) in enumerate(L):
        p,b = L[i-1] if i else (0,0)
        q,e = L[i+1] if i+1<len(L) else (0,0)
        types.append([(a,p+q,True),(s-a,b+e,False)])
    for X,Y in zip(types,types[1:]):
        for n,d,b in X:
            for m,e,f in Y:
                if n*m and (b or f):
                    H[d*e] += n*m
    return H, types

rng = Random(2607)
Q = 10**65
S1 = (1,1)
def wide():
    s = rng.choice([rng.randrange(2,12),rng.randrange(10**5,10**9)])
    return s,rng.choice([1,s,rng.randrange(1,s+1)])
for case in range(3000):
    L = [S1] + [rng.choice([S1,wide()]) for _ in range(rng.randrange(6))]
    L += [wide(),S1,S1,wide()]
    L += [rng.choice([S1,wide()]) for _ in range(rng.randrange(6))] + [S1]
    J = [i for i in range(1,len(L)-2) if L[i]==L[i+1]==S1]
    J = [i for i in J if L[i-1]!=S1 and L[i+2]!=S1 or rng.randrange(2)]
    F = []
    for i,x in enumerate(L):
        F.append(x)
        if i in J:
            F += [S1]*(1+int(i==J[0] and (len(L)-1+len(J))%2==0))
    H,T = hist(F)
    m = max(s for s,a in F)
    i = rng.choice([i for i,(s,a) in enumerate(F) if s==m])
    s,a = F[i]
    marked = s==a
    dv = T[i][0 if marked else 1][1]
    F[i] = (s-1,a-int(marked))
    H2,_ = hist(F)
    E = Counter()
    for j in (i-1,i+1):
        for n,d,b in T[j]:
            if n and (marked or b):
                E[dv*d] += n
    # Lower enclosure for 30*(R_before-R_after) - incident R weight.
    lo = 0
    for p in H.keys() | H2.keys() | E.keys():
        z = 30*(H[p]-H2[p])-E[p]
        lower = isqrt(Q*Q//p)
        lo += z*(lower+int(z<0))
    assert lo>=0, (case,i,lo)
print("3000 exact-interval checks passed; sampled widths up to 10^9.")

# After peeling to one doubled layer, a tail of length l contributes
# l/2+f(l). Beyond length 3 all additional edges have product 4.
def f(l):
    if l==1:
        return S.Rational(1,2)
    if l==2:
        return 2/S.sqrt(6)+1/S.sqrt(3)-1
    return 3/S.sqrt(6)+1/S.sqrt(2)-S.Rational(3,2)

def build(l,r):
    L = [S1]*l + [(2,1)] + [S1]*r
    G = nx.Graph()
    for i,((s,a),(t,b)) in enumerate(zip(L,L[1:])):
        G.add_edges_from(((i,x),(i+1,y)) for x in range(s) for y in range(t)
                         if x<a or y<b)
    return G

for N in range(5,24,2):
    for l in range(1,N):
        G = build(l,N-l)
        H = Counter(G.degree[u]*G.degree[v] for u,v in G.edges)
        R = sum(n/S.sqrt(p) for p,n in H.items())
        assert nx.radius(G)==(N+1)//2
        assert S.simplify(R-N*S.Rational(1,2)-f(l)-f(N-l))==0

assert (f(1)-f(3)).is_positive and (f(3)-f(2)).is_positive
gap = S.expand(f(2)+f(3)-S.Rational(1,2))
assert gap.is_positive
print("Tail excess f(1), f(2), f(l>=3):", [f(i) for i in (1,2,3)])
print("Exact minimum for odd span >=5 (tail lengths 2 and >=3):",gap)
G = build(2,5)
print("Attaining final layer widths [1,1,2,1,1,1,1,1]:",
      "radius",nx.radius(G),"edge products",sorted(Counter(
          G.degree[u]*G.degree[v] for u,v in G.edges).items()))
```
