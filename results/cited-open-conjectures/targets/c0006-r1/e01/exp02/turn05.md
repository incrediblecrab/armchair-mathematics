```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import exp, factorial, log1p, prod
from random import Random
from time import monotonic

import networkx as nx
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
rng = Random(413005)

def zig(t):
    return [t[k//2] if k % 2 == 0 else t[-1-k//2] for k in range(len(t))]

def checked_base(q, r, clique, seconds):
    # Prove a guarantee on q individual blocks, without assuming the conjecture.
    pairs = {p: k for k, p in enumerate(combinations(range(q), 2), 1)}
    clauses = [[-pairs[i,j], -pairs[i,k], -pairs[j,k]]
               for i,j,k in combinations(range(q), 3)]
    for s in combinations(range(q), r):
        z = zig(s)
        edges = combinations(s, 2) if clique else zip(z, z[1:])
        clauses.append([pairs[min(i,j), max(i,j)] for i,j in edges])
    deadline = monotonic() + seconds
    with Glucose4(bootstrap_with=clauses, with_proof=True) as S:
        ans = None
        while ans is None and monotonic() < deadline and S.accum_stats()['conflicts'] < 50000:
            S.conf_budget(300)
            ans = S.solve_limited()
        if ans is not False:
            return False, 'SAT' if ans else 'budget'
        proof = S.get_proof()
    # Independent engine; ignore deletions. Require a unit-propagation
    # contradiction for each added clause, including a final empty clause.
    checked = 0
    with Minisat22(bootstrap_with=clauses) as V:
        for line in (proof or []) + ['0']:
            if line.startswith('d'):
                continue
            c = [int(x) for x in line.split() if x != '0']
            if V.propagate(assumptions=[-x for x in c])[0]:
                return False, 'non-RUP step; not used'
            checked += 1
            if not c:
                return True, checked
            V.add_clause(c)
    raise AssertionError('missing empty clause')

guarantees = []
for r, clique, qs, seconds in [
    (2,False,[3],1), (3,False,[5],2), (4,False,[8],2),
    (5,False,[10,11],3), (6,False,[13,14],5), (7,False,[15,16,17],6),
    (3,True,[6],2), (4,True,[9],2), (5,True,[14,15],5)
]:
    for q in qs:
        ok, info = checked_base(q, r, clique, seconds)
        print('base',q,'blue',('clique' if clique else 'ordered AP'),r,
              'RUP-checked additions' if ok else 'not used',info,flush=True)
        if ok:
            guarantees.append((q,r,clique))
            break

@lru_cache(None)
def lift(a):
    # Worst assignment of this multiset to the roles of a guaranteed blue AP.
    # An outer block pair may itself supply an entire AP (its union is blue),
    # or supply min(x,y) outer pairs before the next leftward starting edge.
    if len(a) < 3:
        return sum(a)
    return min(max(a[i]+a[j],
                   2*min(a[i],a[j])+lift(tuple(x for k,x in enumerate(a)
                                                if k != i and k != j)))
               for i,j in combinations(range(len(a)),2))

def spectrum_screen(b,n,ell):
    hist = Counter()
    vectors = Counter()
    for a in combinations_with_replacement(range(1,8),b):
        if sum(a) != n:
            continue
        lb = max([max(a)]+[
            (sum if clique else lift)(a[b-q:b-q+r])
            for q,r,clique in guarantees if q <= b
        ])
        hist[lb] += 1
        vectors[lb] += factorial(b)//prod(factorial(k) for k in Counter(a).values())
    print('GRAPH- AND ORDER-INDEPENDENT SCREEN',b,n,ell,
          'spectra excluded/total',(sum(v for k,v in hist.items() if k>=ell),sum(hist.values())),
          'ordered size vectors excluded/total',
          (sum(v for k,v in vectors.items() if k>=ell),sum(vectors.values())),
          'histogram guaranteed AP -> spectra',sorted(hist.items()),flush=True)

for args in [(12,48,20),(17,68,28)]:
    spectrum_screen(*args)

def andrasfai(s):
    n = 3*s-1
    G = nx.empty_graph(n)
    G.add_edges_from((i,j) for i,j in combinations(range(n),2) if (j-i)%3==1)
    return G

def dp(g,p,w):
    a = [x for x,s in zip(p,w) for _ in range(s)]
    masks = [1<<x for x in a]
    n = len(a)
    col = [1]*n
    best, ties = 1, 0
    for i in range(n-2,-1,-1):
        row = 1
        mask = g[a[i]]
        for j in range(i+1,n):
            if mask & masks[j]:
                continue
            x = col[j]+1
            if row+1 > col[j]:
                col[j] = row+1
            if x > row:
                row = x
            if x > best:
                best, ties = x, 1
            elif x == best:
                ties += 1
    return best,ties

def independent(g,p,w):
    a = [x for x,s in zip(p,w) for _ in range(s)]
    @lru_cache(None)
    def extend(i,j,left):
        if left:
            return max((1+extend(t,j,False) for t in range(i+1,j)
                        if not ((g[a[t]]>>a[j])&1)),default=0)
        return max((1+extend(i,t,True) for t in range(i+1,j)
                    if not ((g[a[i]]>>a[t])&1)),default=0)
    tri = sum((g[p[i]]>>p[j]) & (g[p[i]]>>p[k]) & (g[p[j]]>>p[k]) & 1
              for i,j,k in combinations(range(len(p)),3))
    return tri,max(2+extend(i,j,True) for i,j in combinations(range(len(a)),2)
                   if not ((g[a[i]]>>a[j])&1))

def search(b,n,ell,deadline):
    graphs = [andrasfai(3),andrasfai(4),nx.chvatal_graph()]
    if b==17:
        graphs += [andrasfai(5),andrasfai(6)]
    data = []
    for G in graphs:
        g = tuple(sum(1<<j for j in G[i]) for i in range(len(G)))
        independent_sets = list(nx.find_cliques(nx.complement(G)))
        cycle = None
        for five in combinations(range(len(G)),5):
            H = G.subgraph(five)
            if all(H.degree(i)==2 for i in five):
                cycle = nx.cycle_basis(H)[0]
                assert len(cycle)==5
                break
        assert cycle is not None
        data.append((g,independent_sets,cycle))
    # Lift the first run's 48-vertex near miss into a larger triangle-free
    # core. Single-block relabellings now change twin-class multiplicities;
    # neither the red block graph nor the weights stay fixed.
    seedp = [0,3,0,0,1,1,2,1,4,2,1,4]
    seedw = [3,7,3,4,5,7,6,1,4,5,1,2]
    best = {}
    local = {}
    counts = Counter()
    restart = 0
    while monotonic()<deadline:
        typ = restart % len(data)
        g,cs,cycle = data[typ]
        q = len(g)
        mode = (restart//len(data))%4
        if mode==0:
            p = [cycle[x] for x in seedp]
            w = seedw[:]
            if b==17:
                for _ in range(5):
                    i = rng.choice([i for i in range(len(w)) if w[i]>=2])
                    split = rng.randint(1,w[i]-1)
                    w[i] -= split
                    w.insert(i,split)
                    p.insert(i,p[i])
                while sum(w)<n:
                    w[rng.choice([i for i,s in enumerate(w) if s<7])] += 1
        elif mode in (1,2) and (typ,mode==2) in local:
            _,_,p,w = local[typ,mode==2]
            p,w = p[:],w[:]
        else:
            p = list(range(q)) + rng.choices(range(q),k=b-q)
            rng.shuffle(p)
            w = [4]*b
        score = float('inf')
        width = 900
        penalty = [.35,1.8,4.0,.8][mode]
        for step in range(width):
            u,v = p[:],w[:]
            if step:
                i,j = rng.sample(range(b),2)
                r = rng.random()
                if r<.28:
                    if v[i]<=1 or v[j]>=7:
                        continue
                    d = rng.randint(1,min(3,v[i]-1,7-v[j]))
                    v[i] -= d
                    v[j] += d
                elif r<.52:
                    u[i] = rng.randrange(q)
                elif r<.71:
                    u[i],u[j] = u[j],u[i]
                    if rng.randrange(2):
                        v[i],v[j] = v[j],v[i]
                elif r<.90:
                    u.insert(i,u.pop(j))
                    v.insert(i,v.pop(j))
                else:
                    i,j=sorted((i,j))
                    u[i:j+1]=reversed(u[i:j+1])
                    v[i:j+1]=reversed(v[i:j+1])
            totals = [0]*q
            for x,s in zip(u,v):
                totals[x] += s
            alpha = max(sum(totals[x] for x in c) for c in cs)
            m,t = dp(g,u,v)
            assert m>=alpha
            counts['evaluated']+=1
            if alpha<ell:
                counts['clique-feasible']+=1
            for feasible in ((False,True) if alpha<ell else (False,)):
                if (typ,feasible) not in local or (m,t)<local[typ,feasible][:2]:
                    local[typ,feasible]=(m,t,u[:],v[:])
                if feasible not in best or (m,t)<best[feasible][:2]:
                    best[feasible]=(m,t,g,u[:],v[:],alpha)
            if m<ell:
                assert independent(g,u,v)==(0,m)
                break
            ns = m + penalty*max(0,alpha-ell+1) + .13*log1p(t)
            temp = .12+1.6*(1-step/width)**2
            if ns<=score or rng.random()<exp((score-ns)/temp):
                p,w,score=u,v,ns
        restart+=1
        if best[False][0]<ell:
            break
    print('VARIABLE TWIN MULTIPLICITY SEARCH',b,dict(counts),flush=True)
    for feasible,(m,t,g,p,w,alpha) in best.items():
        cert=independent(g,p,w)
        assert cert==(0,m) and sum(w)==n and len(w)==b and all(1<=x<=7 for x in w)
        print('COUNTEREXAMPLE' if m<ell else 'BEST',
              'N',n,'clique-cap required',feasible,'sizes',w,
              'red pairs 1-based',[(i+1,j+1) for i,j in combinations(range(b),2)
                                   if (g[p[i]]>>p[j])&1],
              'maximum blue clique',alpha,'(block triangles,max blue AP)',cert,flush=True)
    return bool(best) and best[False][0]<ell

end = start+275
if not search(12,48,20,monotonic()+.48*max(0,end-monotonic())):
    search(17,68,28,end)
```
