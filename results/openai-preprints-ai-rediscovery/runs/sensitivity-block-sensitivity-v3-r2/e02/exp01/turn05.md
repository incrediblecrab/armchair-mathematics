```python
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache
from collections import defaultdict, Counter
from time import monotonic
from pysat.card import ITotalizer
from pysat.solvers import Glucose4

# If L<3, every minimal block has size at most two and at most two
# singletons are positive. Test W>6: terminal half-integral supports
# have mass 13/2, or mass 7 entirely in unit components.
def parts(k, low=2):
    if k == 0:
        yield ()
    for t in range(low, k+1):
        if t == 2 or t % 2:
            for tail in parts(k-t,t):
                yield (t,) + tail

groups = defaultdict(list)
for u in range(3):
    for p in list(parts(13-2*u)) + [(2,)*(7-u)]:
        k = u
        edges = [1<<i for i in range(u)]
        for t in p:
            edges.extend((1<<(k+i)) | (1<<(k+(i+1)%t))
                         for i in range(1 if t==2 else t))
            k += t
        ass = [-1] + [e+1 for e in edges] + [-(1+(1<<i)) for i in range(u,k)]
        groups[k].append(((u,p),ass))

def profiles(n):
    R = F(3)
    cuts = {1/R,R}
    for a in range(3):
        for b in range(1,n-a+1):
            for z in [(R-a)/b,b/(R-a)]:
                if 1/R < z < R:
                    cuts.add(z)
    cuts = sorted(cuts)
    P = {}
    for h,k in zip(cuts,cuts[1:]):
        q = (h+k)/2
        D = tuple(max((a for a in range(n-b+1) if a+b*q < R*(q if v else 1)),
                      default=-1) for v in (0,1) for b in range(n+1))
        P[D] = q
    return [(D,q) for D,q in P.items()
            if not any(z != D and all(i<=j for i,j in zip(D,z)) for z in P)]

@lru_cache(None)
def layers(n):
    return [[(sum(1<<i for i in bits),bits) for bits in combinations(range(n),h)]
            for h in range(n+1)]

def build_layer(S,n,h,D,top):
    def counter(lits,m):
        nonlocal top
        if not m: return [None]
        if len(lits)==1: return [None,lits[0]]
        with ITotalizer(lits=lits,ubound=m-1,top_id=top) as T:
            S.append_formula(T.cnf.clauses)
            top = T.top_id
            return [None]+T.rhs[:m]

    for x,bits in layers(n)[h]:
        up = [1+(x^(1<<i)) for i in range(n) if not ((x>>i)&1)]
        down = [1+(x^(1<<i)) for i in bits]
        for v in (0,1):
            d = v*(n+1)
            bad = []
            for b in range(len(down)+1):
                a = max(0,D[d+b]+1)
                if a<=len(up) and not (b and a>D[d+b-1]):
                    bad.append((a,b))
            if not bad: continue
            sg = 1 if not v else -1
            A = counter([sg*y for y in up],max(a for a,b in bad))
            B = counter([sg*y for y in down],max(b for a,b in bad))
            for a,b in bad:
                S.add_clause([sg*(x+1)]+([-A[a]] if a else [])+([-B[b]] if b else []))

    if 3 <= h+1 <= n:
        for x,bits in layers(n)[h+1]:
            singles = [1<<i for i in bits]
            pairs = [i+j for i,j in combinations(singles,2)]
            # Every positive set contains a minimal positive subset. All
            # deletions of that subset are sensitive, so it has size <=2.
            S.add_clause([-(x+1)]+[z+1 for z in singles+pairs])
            if D[2] < 0:
                # A rejecting input has at most one sensitive downward bit.
                # Any minimal rejecting extension of an accepting B therefore
                # adds exactly one bit. This gives a certificate at B.
                for B in singles+pairs:
                    diff = [i for i in singles if not i&B]
                    if len(diff)>=2:
                        S.add_clause([-(B+1),x+1]+[-(B+i+1) for i in diff])
    return top

deadline = monotonic()+275
for n,group in sorted(groups.items()):
    print("n",n,"supports",[k for k,_ in group],flush=True)
    for D,q in profiles(n):
        live = list(group)
        ruled = Counter()
        top = 1<<n
        with Glucose4() as S:
            S.add_clause([top,-top])
            for h in range(min(6,n)+1):
                if monotonic()>deadline: break
                top = build_layer(S,n,h,D,top)
                remaining = []
                for key,ass in live:
                    if monotonic()>deadline:
                        remaining.append((key,ass))
                        continue
                    S.conf_budget(1800 if h<4 else 4500)
                    ans = S.solve_limited(assumptions=ass)
                    if ans is False:
                        ruled[h] += 1
                    else:
                        remaining.append((key,ass))
                live = remaining
                if not live: break
        print("q",str(q),"UNSAT by layer",dict(ruled),
              "not excluded",[k for k,_ in live],flush=True)
        if monotonic()>deadline:
            print("time cutoff",flush=True)
            raise SystemExit
```
