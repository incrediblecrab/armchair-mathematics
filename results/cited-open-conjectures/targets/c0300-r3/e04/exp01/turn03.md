```python
from fractions import Fraction as F
from itertools import product
from math import lcm
from collections import Counter
import networkx as nx
import numpy as np
from scipy.optimize import linprog

# Close the observed two-terminal profiles under series, parallel, and
# K4-minus-an-edge substitutions. Probabilities below are in units of 1/8.
# A profile (a,b,d,L,U) records terminal degrees, distance capped at 3,
# and the EXACT interval [L,U] for the scaled joint probability.
reps = {}
E = ((0,2),(0,3),(1,2),(1,3),(2,3))

def glue(edges, graphs):
    k = 1 + max(v for e in edges for v in e)
    H = nx.empty_graph(k)
    for (a,b), G in zip(edges, graphs):
        m = {0:a, 1:b}
        for v in G:
            if v not in m:
                m[v] = k
                k += 1
        H.add_edges_from((m[u],m[v]) for u,v in G.edges)
    return H

def obstruction(H, length):
    K = H.copy()
    if length:
        nx.add_path(K, [0] + list(range(len(K),len(K)+length-1)) + [1])
    assert nx.check_planarity(K)[0] and max(dict(K.degree()).values()) <= 3
    assert not any(nx.triangles(K).values())
    sets = list(nx.find_cliques(nx.complement(K)))
    A = np.array([[int(v in I) for v in range(len(K))] for I in sets])
    r = linprog(-np.ones(len(K)), A_ub=A, b_ub=np.ones(len(sets)), method="highs-ds")
    assert r.success
    q = [F(float(z)).limit_denominator(10**7) for z in r.x]
    D = lcm(*(z.denominator for z in q))
    w = [int(D*z) for z in q]
    alpha = max(sum(w[v] for v in I) for I in sets)
    assert min(w) >= 0 and 8*alpha < 3*sum(w)
    print("STRICT", "length",length,"edges",sorted(K.edges()),"weights",w,
          "weight sum",sum(w),"alpha_w",alpha,"gap",3*sum(w)-8*alpha,flush=True)
    raise SystemExit

def add(key, build):
    if key in reps:
        return
    a,b,d,L,U = key
    H = build()
    assert H.degree(0)==a and H.degree(1)==b
    assert min(3,nx.shortest_path_length(H,0,1)) == d
    assert max(dict(H.degree()).values()) <= 3 and not any(nx.triangles(H).values())
    T = H.copy()
    T.add_edge(0,1)
    assert nx.check_planarity(T)[0]
    if L > U:
        obstruction(H,0)
    if d >= 2 and (U < 1 or L > 2):
        obstruction(H,2 if U < 1 else 3)
    reps[key] = H
    rev = (b,a,d,L,U)
    if rev not in reps:
        reps[rev] = nx.relabel_nodes(H,{0:1,1:0})

def cycle(n):
    return nx.relabel_nodes(nx.cycle_graph(n),{1:n//2,n//2:1})

def marked6(s):
    G = nx.from_graph6_bytes(s.encode())
    order = [len(G)-2,len(G)-1,*range(len(G)-2)]
    return nx.relabel_nodes(G,{v:i for i,v in enumerate(order)})

add((1,1,1,0,0),lambda: nx.path_graph(2))
# C4, C6, C8: two equal paths in parallel. The remaining seeds have
# exact endpoint certificates from the preceding run.
for n,L,U in [(4,1,3),(6,0,2),(8,0,3)]:
    add((2,2,min(3,n//2),L,U),lambda n=n: cycle(n))
for s,L,U in [("MH?]?F?GK?b@AO@O?",1,2),("MAo}@e?GG@?A?B?B?",2,3)]:
    G = marked6(s)
    add((2,2,min(3,nx.shortest_path_length(G,0,1)),L,U),lambda G=G:G)

bits = np.array([[(m>>i)&1 for m in range(16)] for i in range(4)])
B = np.vstack([np.ones(16,dtype=int),bits])
C = np.array([bits[a]*bits[b] for a,b in E])
D = np.vstack([C,-C])
obj = bits[0]*bits[1]
rhs = [8,3,3,3,3]
def rational(v):
    return [F(float(x)).limit_denominator(10**7) for x in v]

def wheatstone(bounds):
    # Condition on the four skeleton bits. Conversely, for any feasible
    # law on those bits, sample each child conditional on its two bits.
    # This glues the exact child laws without additional constraints.
    h = [u for l,u in bounds] + [-l for l,u in bounds]
    ans = []
    for sign in (1,-1):
        r = linprog(sign*obj,A_eq=B,b_eq=rhs,A_ub=D,b_ub=list(map(float,h)),
                    method="highs-ds")
        if r.status == 2:
            return None
        assert r.success,r.message
        p = np.array(rational(r.x),dtype=object)
        y = np.array(rational(r.eqlin.marginals),dtype=object)
        z = np.array(rational(r.ineqlin.marginals),dtype=object)
        assert min(p)>=0 and all(B@p==rhs) and all(D@p<=h)
        assert max(z)<=0 and all(y@B+z@D<=sign*obj)
        val = obj@p
        assert sign*val==y@rhs+z@h
        ans.append(val)
    return tuple(ans)

cache = {}
processed = set()
wheat_hist = Counter()
rounds = 0
while True:
    old = list(reps)
    rounds += 1
    for A,Bb in product(old,repeat=2):
        a,b,d,l,u = A
        c,e,f,h,k = Bb
        if b+c <= 3:
            # Condition on the middle bit and apply the two-event
            # Frechet bounds separately in each of its two states.
            L = max(0,l+h-3,1-u-k)
            U = 3-max(0,l-k,h-u)
            add((a,e,min(3,d+f),L,U),
                lambda:glue(((0,2),(2,1)),(reps[A],reps[Bb])))
        if a+c<=2 and b+e<=2 and d+f>=4:
            add((a+c,b+e,min(d,f),max(l,h),min(u,k)),
                lambda:glue(((0,1),(0,1)),(reps[A],reps[Bb])))
    # At each internal vertex of K4-e the degree budget is 3, and at
    # each terminal it is 2. Thus all five inputs must have leaf ports.
    leaves = [s for s in reps if s[:2]==(1,1)]
    for S in product(leaves,repeat=5):
        if S in processed:
            continue
        processed.add(S)
        a,b,c,e,f = (s[2] for s in S)
        if min(a+b+f,c+e+f)<4:
            continue
        bounds = tuple(s[3:] for s in S)
        if bounds not in cache:
            cache[bounds] = wheatstone(bounds)
        val = cache[bounds]
        build = lambda:glue(E,[reps[s] for s in S])
        if val is None:
            obstruction(build(),0)
        wheat_hist[val] += 1
        add((2,2,min(3,a+c,b+e),*val),build)
    if len(reps)==len(old):
        break

print("fixed point after rounds",rounds,"ordered profiles",len(reps))
for a,b in ((1,1),(1,2),(2,2)):
    print("degrees",a,b,"(capped distance, 8L, 8U):",
          sorted((d,str(l),str(u)) for i,j,d,l,u in reps if (i,j)==(a,b)))
print("legal labeled Wheatstone substitutions by (8L,8U):",
      sorted((str(l),str(u),k) for (l,u),k in wheat_hist.items()))
print("all nonadjacent profiles contain t=1/4:",
      all(l<=2<=u for a,b,d,l,u in reps if d>=2))
# Any census seed with the same interval and degrees (2,2) can replace
# its representative: it cannot enter parallel or K4-e directly, and
# its first series composition has capped distance 3 whether d=2 or 3.
```
