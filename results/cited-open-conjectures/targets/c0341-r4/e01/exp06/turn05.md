```python
from itertools import combinations
from functools import lru_cache
from time import monotonic
from pysat.solvers import Cadical195

# Test an invariant strong enough for arbitrary depth. At k=3,4,5 lift
# each k=2 boundary profile by adding k-2 colors on each parity class.
# k>=6 then has a two-color reduction on each tile (constants checked below).
start = monotonic()
even, odd = 21, 42
pairs = sorted((1 << a) | (1 << b) for a,b in combinations(range(5),2))
def columns(r,n):
    return tuple(sum(((v >> c) & 1) << i for i,v in enumerate(r)) for c in range(n))
profiles = []
keys = set()
def gen(r):
    if len(r) == 6:
        if not (r[-1] & r[0]):
            key = tuple(sorted(columns(r,5)))
            if key not in keys:
                keys.add(key)
                profiles.append(tuple(r))
        return
    for p in pairs:
        if not r or not (p & r[-1]):
            gen(r+[p])
gen([])
assert len(profiles) == 13
collapsed = {i for i,r in enumerate(profiles) if r[0] == r[2] == r[4]}
def lift(j,k):
    return tuple(v | sum(1 << (5+2*t+(i%2)) for t in range(k-2))
                 for i,v in enumerate(profiles[j]))

def tile(w):
    if w == -1:
        paths = [(6,i) for i in range(6)]
        fixed = [(i,(i+1)%6) for i in range(6)]
    else:
        paths = [(i,6+i) for i in range(6)]
        paths += [(i,6+(i+d)%6) for i in range(w,6,2) for d in (-1,1)]
        fixed = [(z+i,z+(i+1)%6) for z in (0,6) for i in range(6)]
    adj = {}
    for e,(u,v) in enumerate(paths+fixed):
        for a,b in ((u,v),(v,u)):
            adj.setdefault(a,[]).append((b,e))
    cycles = set()
    def dfs(root,u,seen,first,edges):
        for v,e in adj[u]:
            if v == root and first < u:
                es = edges+(e,)
                mov = tuple(sorted(f for f in es if f < len(paths)))
                nf = len(es)-len(mov)
                if mov:
                    assert len(mov)%2 == 0
                    cycles.add((mov,nf))
                else:
                    assert nf%2 == 0
            elif v > root and not (seen >> v & 1):
                dfs(root,v,seen | (1 << v),v if root == u else first,edges+(e,))
    for u in adj:
        dfs(u,u,1 << u,100,())
    return paths,tuple(sorted(cycles))
tiles = {w:tile(w) for w in (-1,0,1)}

@lru_cache(None)
def parts(n,m,cap):
    if m == 0:
        return ((),) if n == 0 else ()
    return tuple((a,)+t for a in range(max(1,n-cap*(m-1)),min(cap,n-m+1)+1)
                 for t in parts(n-a,m-1,cap))

def var(k,e,l):
    return (2*k-1)*e+l
@lru_cache(None)
def girth_cnf(k,w):
    paths,cycles = tiles[w]
    top = 2*k-1
    cnf = set()
    # Literal (e,l) means positive length <=l, with the parity of l.
    # Neither parity selected represents an unrestricted length >=2k.
    for e in range(len(paths)):
        V = lambda l: var(k,e,l)
        cnf.add((-V(top),-V(top-1)))
        for l in range(1,top-1):
            cnf.add((-V(l),V(l+2)))
    for es,nf in cycles:
        for size in range(3,2*k+2,2):
            for ls in parts(size-nf,len(es),top):
                cnf.add(tuple(-var(k,e,l) for e,l in zip(es,ls)))
    return tuple(sorted(cnf))

# Enumerate all integral couplings, quotienting permutations of colors with
# the same outer mask. At most three inner colors have non-parity masks.
def couplings(inn,out,n):
    ic = columns(inn,n)
    oc = columns(out,n)
    exc = [m for m in ic if m not in (even,odd)]
    assert len(exc) <= 3
    groups = {}
    for c,m in enumerate(oc):
        groups[m] = groups.get(m,0) | (1 << c)
    groups = tuple(groups.values())
    def place(t,pool,sets):
        if t < len(exc):
            m = exc[t]
            for g in groups:
                avail = pool & g
                if avail:
                    b = avail & -avail
                    yield from place(t+1,pool^b,tuple(s | b if m >> i & 1 else s
                                                     for i,s in enumerate(sets)))
        else:
            gs = tuple(g & pool for g in groups if g & pool)
            def split(i,need,A):
                if i == len(gs):
                    if need == 0:
                        yield tuple(s | (A if j%2 == 0 else pool^A)
                                    for j,s in enumerate(sets))
                    return
                g = gs[i]
                lo = max(0,need-sum(h.bit_count() for h in gs[i+1:]))
                a = 0
                for count in range(min(need,g.bit_count())+1):
                    if count >= lo:
                        yield from split(i+1,need-count,A|a)
                    bit = g & -g
                    a |= bit
                    g ^= bit
            yield from split(0,ic.count(even),0)
    yield from place(0,(1 << n)-1,(0,)*6)

def fail_clause(k,xs):
    # For overlap x, precisely the odd lengths <=2x-1 and even lengths
    # <=2(k-x)-2 fail. These two literals cover all such lengths.
    return tuple(var(k,e,l) for e,x in enumerate(xs)
                 for l in (2*x-1,2*(k-x)-2) if l > 0)

def bad(k,w,j,S):
    paths,cycles = tiles[w]
    n = 2*k+1
    out = lift(j,k)
    sig = set()
    if w == -1:
        for cs in combinations(range(n),k):
            h = sum(1 << i for i in cs)
            sig.add(tuple((h & t).bit_count() for t in out))
    else:
        for i in S:
            for inn in couplings(lift(i,k),out,n):
                sig.add(tuple((inn[a] & out[b-6]).bit_count() for a,b in paths))
    with Cadical195(bootstrap_with=girth_cnf(k,w)) as s:
        for xs in sorted(sig):
            s.add_clause(fail_clause(k,xs))
        if not s.solve():
            return None
        m = set(s.get_model())
        L = tuple(next((l for l in range(1,2*k) if var(k,e,l) in m),2*k+1)
                  for e in range(len(paths)))
        assert all((d := nf+sum(L[e] for e in es))%2 == 0 or d >= 2*k+3
                   for es,nf in cycles)
        assert not any(all((x <= l//2 if l%2 else x >= k-l//2)
                           for x,l in zip(xs,L)) for xs in sig)
        return L

# For opposite classes of links, where class=(length+i+j) mod 2
# (the hub has index 0), the two links plus shortest arcs give an odd
# cycle. Check the maximum possible sum of those two arc lengths.
def arc(i,j):
    return min((i-j)%6,(j-i)%6)
for w in (-1,0,1):
    paths,_ = tiles[w]
    gap = max(arc(b%6,d%6)+(0 if w == -1 else arc(a,c))
              for (a,b),(c,d) in combinations(paths,2))
    print("tile",w,"maximum closing-arc cost",gap,flush=True)
    assert gap <= 6

# Thus the two class minima sum to >=2k-3. For k>=6 shorten by 2
# every link in the class with larger minimum (choose an absent class
# if possible). Its shortened minimum is >=k-3. An odd cycle has an
# odd count from each class. If only one link is shortened it loses 2;
# otherwise one link of each class contributes >=2k-5 after shortening,
# and two more shortened links contribute >=2(k-3), totaling >=2k+1.
# Choose one new color per ring parity, orienting the two tiles' sides
# so that precisely the shortened class has mismatching path parity.
# This lifts every compatible (2k-1:k-1) boundary pair to (2k+1:k).
for k in (3,5,4):
    S = set(range(13))
    lost = {j for j in sorted(S) if bad(k,-1,j,S) is not None}
    S -= lost
    print("k",k,"hub removed",sorted(lost),"elapsed",round(monotonic()-start,1),flush=True)
    while S:
        lost = set()
        for j in sorted(S):
            for w in (0,1):
                witness = bad(k,w,j,S)
                if witness is not None:
                    print("local invariant failure",k,w,j,witness,flush=True)
                    lost.add(j)
                    break
        S -= lost
        print("k",k,"annulus removed",sorted(lost),"elapsed",round(monotonic()-start,1),flush=True)
        if not lost:
            break
    print("FIXED",k,"profiles",sorted(S),"U=k profiles",sorted(S & collapsed),
          "girth clause counts",[len(girth_cnf(k,w)) for w in (-1,0,1)],flush=True)
```
