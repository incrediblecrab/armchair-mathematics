```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
from pysat.solvers import Solver

# In a strip between consecutive unfilled gaps, every interface p-tip-q
# is a two-edge dual cut. A simple crossing path uses exactly one edge
# of each such cut. Test the two halves of each crossed filling separately.
def stack(n):
    F = set(combinations(range(4), 3))
    for z in range(4, n):
        f = tuple(range(z-3, z))
        F.remove(f)
        F.update((u,v,z) for u,v in combinations(f,2))
    return sorted(F)

def incidence(F):
    I = defaultdict(list)
    for i,f in enumerate(F):
        for e in combinations(f,2):
            I[e].append(i)
    return I

def edge(u,v):
    return tuple(sorted((u,v)))

def paths(D,f,g,seen):
    if f == g:
        yield ()
        return
    for v,e in D[f]:
        if v not in seen:
            for tail in paths(D,v,g,seen | {v}):
                yield (e,) + tail

def component(N,h):
    S, todo = {h}, [h]
    while todo:
        for v in N[todo.pop()] - S:
            S.add(v)
            todo.append(v)
    return S

@lru_cache(None)
def half(n,E,h,ends):
    N = [set() for _ in range(n)]
    for u,v in E:
        N[u].add(v)
        N[v].add(u)
    assert set(ends) <= N[h]
    def var(v,c):
        return 4*v+c+1
    with Solver(name="g3") as sol:
        for v,U in enumerate(N):
            sol.add_clause([var(v,c) for c in range(4)])
            for a,b in combinations(range(4),2):
                sol.add_clause([-var(v,a),-var(v,b)])
            if v != h and U:
                for T in combinations(range(4),min(3,len(U))-1):
                    sol.add_clause([var(w,c) for w in U for c in range(4) if c not in T])
        sol.add_clause([var(h,0)])
        if not sol.solve(assumptions=[-var(t,0) for t in ends]):
            return False
        pos = set(sol.get_model())
        c = [next(a for a in range(4) if var(v,a) in pos) for v in range(n)]
        assert all(len({c[w] for w in U}) >= min(3,len(U))
                   for v,U in enumerate(N) if v != h)
        assert c[h] == 0 and all(c[t] for t in ends)
        return True

bad_example = None
grand = Counter()
for n in range(4,13):
    F = stack(n)
    counts, bad = Counter(), Counter()
    for (u,v),(i,j) in sorted(incidence(F).items()):
        z, = set(F[i]) - {u,v}
        t, = set(F[j]) - {u,v}
        I = incidence([f for k,f in enumerate(F) if k not in (i,j)])
        D = defaultdict(list)
        for e,fs in I.items():
            if len(fs)==2:
                f,g = fs
                D[f].append((g,e))
                D[g].append((f,e))
        for p,x,q,y in ((u,z,v,t),(z,u,t,v)):
            for a,b in product((p,q),repeat=2):
                start, end = edge(a,x), edge(b,y)
                f, = I[start]
                g, = I[end]
                for interior in paths(D,f,g,{f}):
                    cut = (start,) + interior + (end,)
                    E = I.keys() - set(cut)
                    N = [set() for _ in range(n)]
                    for w,s in E:
                        N[w].add(s)
                        N[s].add(w)
                    S,T = component(N,p), component(N,q)
                    assert not S&T and len(S|T)==n
                    for h,V in ((p,S),(q,T)):
                        vs = sorted(V)
                        ren = dict(zip(vs,range(len(vs))))
                        sub = tuple(sorted((ren[w],ren[s]) for w in vs for s in N[w] if w<s))
                        ends = tuple(sorted(ren[w] for w in (x,y) if w in V))
                        counts[len(ends)] += 1
                        if not half(len(V),sub,ren[h],ends):
                            bad[len(ends)] += 1
                            if bad_example is None:
                                bad_example = n,(u,v),(p,x,q,y),cut,h,vs,sub,ends
    grand.update(counts)
    print("order; halves by number of attached tips; failures:",
          n,sorted(counts.items()),sorted(bad.items()),flush=True)
print("totals",sorted(grand.items()),"distinct ordered rooted half instances",half.cache_info().currsize,
      "first failed sufficient condition",bad_example)

# Surviving matching edge joins tips of different pieces at the SAME pole.
# Each tip already sees 0. At degree 1 its new mate must be nonzero;
# at degree 2 the mate must also avoid the one other seen color.
# At higher degree there is no demand. Permute the right piece fixing 0.
perms = [(0,*p) for p in permutations((1,2,3))]
choices = Counter()
for cL,cR in product((1,2,3),repeat=2):
    for fL,fR in product((None,1,2,3),repeat=2):
        k = sum((fL is None or s[cR]!=fL) and (fR is None or s[fR]!=cL)
                for s in perms)
        assert k
        choices[k] += 1
print("allowable permutations at a surviving matching edge:",sorted(choices.items()))
```
