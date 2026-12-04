```python
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import gcd, lcm

import networkx as nx
import numpy as np
from pysat.solvers import Solver
from scipy.optimize import linprog

codes = [
    'IqMAHGQAW','Gr`HOk','Kl_GICW@GCcH','Kr?GHCXQ?GoP',
    'Ml_GGD@E?G_P?PGG_','Ml_IG_@?GQcC@C?`_','Ml`G?C@CgA?PAIH@?',
    'Ml`G_C@?hA?CAD@B?','Mr?GGC`EIO?`?`_O_','Ohe?IC?GG@?JCG?a??WW@',
    'Ol_GGC@OGo?`?`?O_CH?`','Ol_IG_@?GAcC?CAA__OCH',
    'Ol_IG_@?GAcO?H?C@@GGE','Ol`G?C@CgA?@?`?I@?hGC',
    'Ol`G?C@CgA?P?I?@@?XGA','Ol`G_C@?hA?C?D?@@?WGQ',
    'Or?GGC@AIO?`?`_OcC?_`','Or?GGC@GGoh?@@?__GK@@',
    'Or?GGC`EI??@@@AAoG?CH','Or?GGC`EIO?@@@?@OGGCE',
    'Or?GHCHO??`@?D@AOOG`C']
parents = [nx.from_graph6_bytes(s.encode()) for s in codes]
for L in (12,16):
    G = nx.Graph()
    for i in range(L):
        G.add_edges_from([(i,(i+1)%L),(i,L+i),(L+i,L+(i+2)%L)])
    parents.append(G)

def patches():
    for pid,G in enumerate(parents):
        ok,E = nx.check_planarity(G)
        assert ok
        aut = list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
        def after(v,u):
            s = list(E.neighbors_cw_order(v))
            i = s.index(u)
            return s[i+1:]+s[:i]
        for u,v in sorted(tuple(sorted(e)) for e in G.edges):
            if (u,v)!=min(tuple(sorted((f[u],f[v]))) for f in aut):
                continue
            V = sorted(set(G)-{u,v})
            H = nx.relabel_nodes(G.subgraph(V),dict(zip(V,range(len(V)))),copy=True)
            bd = tuple(V.index(x) for x in after(u,v)+after(v,u))
            autos = list(nx.isomorphism.GraphMatcher(H,H).isomorphisms_iter())
            layouts = set()
            for s in (bd,bd[::-1]):
                for i in range(4):
                    a,b,c,d = s[i:]+s[:i]
                    layouts.add(min(tuple(f[x] for x in (a,b,d,c)) for f in autos))
            yield (pid,u,v),H,bd,sorted(layouts)

# A straight (AB)^k projects onto its two-patch base by forgetting the
# motif index. Thus every base certificate works for all k, not just even k.
# Try to certify 11/28, the sharp upper bound whenever an L=16 patch occurs.
def intvec(xs):
    a = [F(float(x)).limit_denominator(10**7) for x in xs]
    d = lcm(*(x.denominator for x in a))
    z = [int(x*d) for x in a]
    g = gcd(*z)
    assert g>0
    return [v//g for v in z]

def law_in_order(law,bd,t):
    ix = [bd.index(v) for v in t]
    out = [0]*16
    for m,c in enumerate(law):
        j = sum(((m>>a)&1)<<i for i,a in enumerate(ix))
        out[j] += c
    return tuple(out)

def hard_laws(H,bd):
    n = len(H)
    maximal = list(nx.find_cliques(nx.complement(H)))
    B = np.array([[int(v in s) for v in range(n)] for s in maximal],dtype=np.int8)
    lp = linprog(-np.ones(n),A_ub=B,b_ub=np.ones(len(B)),method="highs-ds")
    assert lp.success
    W = intvec(lp.x)
    z = max(sum(W[v] for v in s) for s in maximal)
    assert min(W)>=0 and F(z,sum(W))==F(11,28)
    rows, masks = [],[]
    for m in range(16):
        s = [v for i,v in enumerate(bd) if m>>i&1]
        if any(H.has_edge(a,b) for a,b in combinations(s,2)):
            continue
        free = set(H)-set(bd)
        for v in s:
            free.difference_update(H[v])
        cs = nx.find_cliques(nx.complement(H.subgraph(free))) if free else [()]
        for c in cs:
            S = tuple(s)+tuple(c)
            if sum(W[v] for v in S)==z:
                assert all(not H.has_edge(a,b) for a,b in combinations(S,2))
                rows.append(sum(1<<v for v in S))
                masks.append(m)
    B = np.array([[(s>>v)&1 for s in rows] for v in range(n)],dtype=np.int8)
    masks = np.array(masks)
    rng = np.random.default_rng(7461)
    dirs = [np.zeros(16),*np.eye(16),*(-np.eye(16))]
    dirs += list(rng.integers(-20,21,size=(96,16)))
    laws = {}
    rejected = 0
    for direction in dirs:
        lp = linprog(direction[masks],A_eq=np.ones((1,len(rows))),b_eq=[1],
                     A_ub=-B,b_ub=np.full(n,-11/28),method="highs-ds")
        assert lp.success
        ix = np.flatnonzero(lp.x>1e-10)
        cnt = intvec(lp.x[ix])
        D = sum(cnt)
        if min(cnt)<0 or any(28*sum(c*int(B[v,i]) for c,i in zip(cnt,ix))<11*D
                            for v in range(n)):
            rejected += 1
            continue
        h = [0]*16
        for c,i in zip(cnt,ix):
            h[masks[i]] += c
        g = gcd(*h)
        key = tuple(x//g for x in h)
        witness = tuple((c,rows[i]) for c,i in zip(cnt,ix))
        if key not in laws or len(witness)<len(laws[key]):
            laws[key] = witness
    assert laws
    return W,z,laws,rejected

colors = list(combinations(range(5),2))
ren = [tuple(colors.index(tuple(sorted((f[i],f[j])))) for i,j in colors)
       for f in permutations(range(5))]
orb = {}
for t in product(range(10),repeat=4):
    if t not in orb:
        for f in ren:
            orb[tuple(f[x] for x in t)] = t
reps = sorted(set(orb.values()))
def soft_laws(H,bd):
    x = lambda v,c: 1+5*v+c
    laws = set()
    with Solver(name='g4') as sat:
        for v in H:
            for t in combinations(range(5),4):
                sat.add_clause([x(v,c) for c in t])
            for t in combinations(range(5),3):
                sat.add_clause([-x(v,c) for c in t])
        for a,b in H.edges:
            for c in range(5):
                sat.add_clause([-x(a,c),-x(b,c)])
        for p in reps:
            if not sat.solve(assumptions=[x(v,c) for v,i in zip(bd,p) for c in colors[i]]):
                continue
            true = set(sat.get_model())
            s = {v:sum(1<<c for c in range(5) if x(v,c) in true) for v in H}
            assert all(m.bit_count()==2 for m in s.values())
            assert all(not(s[a]&s[b]) for a,b in H.edges)
            assert all(s[v]==sum(1<<c for c in colors[i]) for v,i in zip(bd,p))
            h = [0]*16
            for c in range(5):
                h[sum(((s[v]>>c)&1)<<i for i,v in enumerate(bd))] += 1
            laws.add(tuple(h))
    assert laws
    return laws

soft,hard = {},{}
for desc,H,bd,ls in patches():
    if desc[0]==22:
        W,z,laws,rejected = hard_laws(H,bd)
        print("hard patch",desc,"tight laws",len(laws),"uncertified proposals discarded",rejected,
              flush=True)
        for t in ls:
            hard[desc,t] = {law_in_order(h,bd,t) for h in laws}
        if desc[1:]==(0,1):
            h,witness = min(laws.items(),key=lambda item:(sum(c for c,m in item[1]),len(item[1])))
            print("local exemplar: survivor order increasing, boundary",bd,"W",W,"z",z,
                  "terminal law",h,"(multiplicity, vertex mask)",witness,flush=True)
    else:
        laws = soft_laws(H,bd)
        for t in ls:
            soft[desc,t] = {law_in_order(h,bd,t) for h in laws}
assert len(soft)==775 and len(hard)==12

# Exact matching test. A mask on A must be contained in the complement
# of the matched mask on B. Hall's inequalities reduce to all upper sets
# of the Boolean lattice, since neighborhoods are increasing with slack.
covers = [(m,m|(1<<i)) for m in range(16) for i in range(4) if not m>>i&1]
up = [S for S in range(1,65535) if all(not(S>>a&1) or S>>b&1 for a,b in covers)]
assert len(up)==166
U = np.array([[(S>>m)&1 for m in range(16)] for S in up],dtype=np.int64)
perm = [15^(((m&3)<<2)|(m>>2)) for m in range(16)]
V = U[:,perm]
def vec(M,h):
    return tuple(sum(int(x)*y for x,y in zip(row,h)) for row in M)
softkeys = sorted(set.union(*soft.values()))
sid = {h:i for i,h in enumerate(softkeys)}
softcaps = np.array([vec(V,h) for h in softkeys])
hardkeys = sorted(set.union(*hard.values()))
need = {h:vec(U,h) for h in hardkeys}
caps = {h:vec(V,h) for h in hardkeys}
available = {}
for h in hardkeys:
    d = sum(h)
    req = np.array([(5*x+d-1)//d for x in need[h]])
    available[h] = set(np.flatnonzero(np.all(softcaps>=req,axis=1)))
softids = {s:{sid[h] for h in hs} for s,hs in soft.items()}

matched,miss = Counter(),[]
for a,hs in hard.items():
    possible = set.union(*(available[h] for h in hs))
    rem = [b for b,ids in softids.items() if not(possible&ids)]
    matched['hard-soft'] += len(soft)-len(rem)
    miss += [(a,b) for b in rem]
    print("layout",a,"base 11/28 versus soft",len(soft)-len(rem),"/",len(soft),
          "distinct compatible five-row profiles",len(possible),flush=True)
Hkeys = sorted(hard)
for i,a in enumerate(Hkeys):
    for b in Hkeys[i:]:
        def fits(h,g):
            d,e = sum(h),sum(g)
            return all(x*e<=y*d for x,y in zip(need[h],caps[g]))
        if any(fits(h,g) for h in hard[a] for g in hard[b]):
            matched['hard-hard'] += 1
        else:
            miss.append((a,b))
assert sum(matched.values())+len(miss)==9378
print("exact cyclic optima 11/28 certified for every k by two-patch lifting:",
      dict(matched),"remaining",len(miss))
print("remaining counts by parent pair:",sorted(Counter(
    (a[0][0],b[0][0]) for a,b in miss).items()))
print("first remaining:",miss[:10])
```
