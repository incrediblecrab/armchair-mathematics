```python
from itertools import combinations
from collections import Counter
from fractions import Fraction as Q
from math import lcm
import networkx as nx
import numpy as np
from scipy.optimize import linprog

G = nx.from_graph6_bytes(b"OqMB?KO?G@?A?B?@?AO?B")
n = len(G)
E = sorted(tuple(sorted(e)) for e in G.edges())
autos = list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
remaining = {d for d in combinations(E,3) if len(set(sum(d,()))) == 6}

def matchings(t):
    if not t:
        yield ()
    for i in range(1,len(t)):
        for m in matchings(t[1:i]+t[i+1:]):
            yield ((t[0],t[i]),)+m

def rational(values, bound):
    qs = [Q(float(v)).limit_denominator(bound) for v in values]
    den = lcm(*(q.denominator for q in qs))
    return den, [q.numerator*(den//q.denominator) for q in qs]

hist = Counter()
examples = {}
unresolved = []
while remaining:
    d = min(remaining)
    orb = {tuple(sorted(tuple(sorted((f[u],f[v]))) for u,v in d)) for f in autos}
    remaining -= orb
    H = G.copy()
    H.remove_edges_from(d)
    terms = tuple(sorted(sum(d,())))
    lo, hi, configs = set(), set(), []
    for m in matchings(terms):
        K = H.copy()
        K.add_edges_from(m)
        if not nx.check_planarity(K)[0]:
            continue
        for j in range(3):
            short = m[:j]+m[j+1:]
            if any(H.has_edge(*e) for e in short):
                continue
            configs.append((short,m[j]))
            lo.update(short)
            hi.add(m[j])
    lo, hi = sorted(lo), sorted(hi)
    assert configs
    masks = [0]
    for v in range(n):
        ban = sum(1<<u for u in H[v])
        masks += [s|(1<<v) for s in masks if not s&ban]
    S = np.array(masks,dtype=np.int64)
    A = np.array([np.ones(len(S))]+[(S>>v)&1 for v in range(n)],dtype=np.int8)
    pairs = lo+hi
    B = np.array([(S>>a)&(S>>b)&1 for a,b in pairs],dtype=np.int8)
    B[:len(lo)] *= -1
    eq = np.array([8]+[3]*n)
    ub = np.array([-1]*len(lo)+[2]*len(hi))
    # Masses sum to 8. Maximize a common extra margin h in the inequalities
    # t_short >= 1+h and t_long <= 2-h for ALL legal re-pairings of this host.
    res = linprog(np.r_[np.zeros(len(S)),-1],A_eq=np.column_stack((A,np.zeros(len(eq)))),
                  b_eq=eq,A_ub=np.column_stack((B,np.ones(len(ub)))),b_ub=ub,
                  bounds=[(0,None)]*len(S)+[(None,None)],method="highs-ds")
    assert res.success, res.message
    js = np.flatnonzero(res.x[:-1]>1e-9)
    for bound in (1000,10000,100000,1000000,10000000):
        D,p = rational([*(res.x[j] for j in js),res.x[-1]],bound)
        w,h = p[:-1],p[-1]
        if min(w)<=0:
            continue
        # Python integers: denominators may differ between primal and dual.
        wv = np.array(w,dtype=object)
        if list(A[:,js]@wv) != [int(b)*D for b in eq]:
            continue
        if any(int(b)*D < t+h for b,t in zip(ub,B[:,js]@wv)):
            continue
        F,yz = rational([*res.eqlin.marginals,*res.ineqlin.marginals],bound)
        y = np.array(yz[:len(eq)],dtype=object)
        z = np.array(yz[len(eq):],dtype=object)
        if max(z)>0 or sum(z)!=-F:
            continue
        if np.max(y@A+z@B)>0:
            continue
        if (y@eq+z@ub)*D != -h*F:
            continue
        break
    else:
        unresolved.append((d,float(res.x[-1])))
        continue
    margin = Q(h,8*D)
    hist[margin] += len(orb)
    if margin not in examples:
        examples[margin] = (d,lo,hi,8*D,[(int(S[j]),v) for j,v in zip(js,w)],
                            F,[(i,v) for i,v in enumerate(yz) if v])
print("exact optimal probability margin : number of labeled deletion triples",
      [(str(v),hist[v]) for v in sorted(hist)],flush=True)
print("uncertified optimizations",unresolved,flush=True)
if hist:
    print("minimum-margin witness (deletions, all short pairs, all long pairs, primal denominator,"
          " (mask,numerator), dual denominator at mass scale 8, nonzero indexed multipliers"
          " [normalization, vertices 0..15, short rows, long rows]):",examples[min(hist)],flush=True)
```
