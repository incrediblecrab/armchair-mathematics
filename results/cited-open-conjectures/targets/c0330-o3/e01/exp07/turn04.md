```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb
from time import monotonic

# Complete the unresolved maximum-degree stratum for m=9. This is a
# relaxation of the joined-cluster search: no exterior profile is excluded.
m, d = 9, 6
q = m-4
need = comb(m,2)-(m+3)//2+1
excess = need-comb(d+1,2)
start = monotonic()

def bitids(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def link(J,i,j):
    J[i] |= 1<<j
    J[j] |= 1<<i

def edges(J):
    return [(i,j) for i in range(len(J)) for j in bitids(J[i]) if i<j]

def common_cliques(J,s):
    full = (1<<len(J))-1
    @lru_cache(None)
    def independent(Z):
        slack = Z.bit_count()-s
        if slack < 0:
            return False
        for i in bitids(Z):
            U = J[i]&Z
            if U:
                if not slack:
                    return False
                # Exclude i, or retain i and exclude all of its neighbors.
                return independent(Z^(1<<i)) or independent(Z^U)
        return True
    for i,j in edges(J):
        if not independent(full & ~(J[i]|J[j])):
            return False
    return True

def exact(J,s):
    n = len(J)
    full = (1<<n)-1
    def witness():
        for D in combinations(range(n),q):
            keep = full ^ sum(1<<v for v in D)
            supp = tuple(v for v in bitids(keep) if J[v]&keep)
            if len(supp)>4:
                continue
            isolates = tuple(v for v in bitids(keep) if not J[v]&keep)
            C = isolates[:s]
            for P in permutations(supp+isolates[s:]):
                if all(not (J[x]>>y & 1) for x,y in zip(P,P[1:])):
                    return C,P
    if witness() is not None:
        return "already contains H",None
    cert = {}
    for i,j in edges(J):
        J[i] ^= 1<<j
        J[j] ^= 1<<i
        r = witness()
        link(J,i,j)
        if r is None:
            return "failed insertion",None
        cert[i,j] = r
    return "STRICT",cert

# Partition J=complement(G) into v, A=N_J(v), W, of orders 1,d,s+2.
# For every a in A, its neighbors in W must be included in a 2-cover
# of J[W]: the other s vertices must be independent to repair va.
# Let h=e_J(A,W), f=e(J[W]). Degree capacity on A gives
# e(J) <= binom(d+1,2)+f+h/2, hence 2f+h >= 2*excess = 20.
# As h<=2d, f>=4. A 1-cover would then be a star whose hub belongs
# to every 2-cover, giving h<=d+(d-f), hence 2f+h<=3d=18.
# Thus the cover number is exactly 2. An isolated vertex of J[W]
# belongs to no 2-cover, so would be isolated in J as well. We search
# the first strict s at this m, for which J cannot have an isolate.
def wtypes():
    seen = set()
    for hubedge in (0,1):
        for c in range(d+1):
            for a in range(d-c-hubedge+1):
                for b in range(a,d-c-hubedge+1):
                    t = 2+a+b+c
                    if t<6 or 2*(hubedge+a+b+2*c+d)<2*excess:
                        continue
                    W = [0]*t
                    if hubedge:
                        link(W,0,1)
                    for i in range(2,t):
                        if i<2+a or i>=2+a+b:
                            link(W,0,i)
                        if i>=2+a:
                            link(W,1,i)
                    E = edges(W)
                    if not all(W) or max(z.bit_count() for z in W)==len(E):
                        continue
                    covers = []
                    keys = []
                    for i,j in combinations(range(t),2):
                        U = (1<<i)|(1<<j)
                        if any(not (U>>x&1 or U>>y&1) for x,y in E):
                            continue
                        covers.append(U)
                        both = (W[i]&W[j]).bit_count()
                        cross = W[i]>>j&1
                        singles = sorted((W[i].bit_count()-both-cross,
                                          W[j].bit_count()-both-cross))
                        keys.append((t,cross,both,*singles))
                    key = min(keys)
                    if key not in seen:
                        seen.add(key)
                        yield W,covers,len(E)

# Enumerate the graph absent from J[A]. Each a starts with potential
# J-degree d inside {v} union A, so at least |N_W(a)| incident edges
# of K_d must be deleted.
ae = tuple(combinations(range(d),2))
by_loss = defaultdict(list)
for r in range(len(ae)+1):
    for lost in combinations(ae,r):
        row = [0]*d
        for i,j in lost:
            link(row,i,j)
        by_loss[r].append((tuple(z.bit_count() for z in row),tuple(row)))

@lru_cache(None)
def options(req, cap):
    return tuple(row for r in range((sum(req)+1)//2,cap+1)
                 for deg,row in by_loss[r] if all(x>=y for x,y in zip(deg,req)))

stats = defaultdict(Counter)
for W,covers,f in wtypes():
    t = len(W)
    s = t-2
    stat = stats[s]
    stat["W types"] += 1
    allowed = sorted({0,*covers,*[1<<i for U in covers for i in bitids(U)]})
    for seq in combinations_with_replacement(allowed,d):
        req = tuple(z.bit_count() for z in seq)
        h = sum(req)
        if 2*f+h<2*excess:
            continue
        if any(W[i].bit_count()+sum(z>>i&1 for z in seq)>d for i in range(t)):
            continue
        cap = f+h-excess
        inside = options(req,cap)
        if not inside:
            continue
        stat["feasible spoke multisets"] += 1
        n = s+m
        base = [0]*n
        for i,z in enumerate(seq):
            link(base,0,i+1)
            for x in bitids(z):
                link(base,i+1,d+1+x)
        for i,j in edges(W):
            link(base,d+1+i,d+1+j)
        for row in inside:
            J = base.copy()
            for i in range(d):
                J[i+1] |= (((1<<d)-1) ^ (1<<i) ^ row[i]) << 1
            stat["under RHS"] += 1
            if not common_cliques(J,s):
                continue
            stat["common cliques"] += 1
            ans,cert = exact(J,s)
            stat[ans] += 1
            if cert is not None:
                Gedges = [(i,j) for i,j in combinations(range(n),2) if not (J[i]>>j&1)]
                print("STRICT",dict(k=4,s=s,n=n,m=m,e=len(Gedges),
                                    RHS=comb(s,2)+s*m+(m+3)//2,
                                    edges=Gedges,repairs=cert),flush=True)
                raise SystemExit
print("m,d,strict complement threshold",m,d,need)
print("counts by s (representatives, not isomorphism classes):",
      {s:dict(c) for s,c in sorted(stats.items())})
print("totals",dict(sum(stats.values(),Counter())),"seconds",round(monotonic()-start,1))
```
