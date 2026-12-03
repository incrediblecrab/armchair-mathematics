```python
from itertools import combinations
from functools import cache
from hashlib import sha256
from math import prod
from time import monotonic
from pysat.solvers import Solver

# Stay at (12 matched pairs, 2 exposed), but target graphs where
# NO perfect matching exists. Deleting hub 0 leaves three odd lobes.
# In each lobe choose a matching covering all vertices except its port.
# The union of these matchings and one hub edge is the structural M.
# Put no color restriction on M in the graph-colorability decision.
#
# After quotienting by vertex relabeling, the nonmatching internal
# edges of each lobe are cycles. Fix those cycles, distinguish port 0
# locally, and pair the remaining one-per-vertex chord incidences.
def partitions(n, least=3):
    if n == 0:
        yield ()
    for k in range(least, n+1):
        for tail in partitions(n-k, k):
            yield (k,)+tail

def cycles(shape):
    base = 0
    E, component = [], []
    for h,k in enumerate(shape):
        E += [(base+i,base+(i+1)%k) for i in range(k)]
        component += [h]*k
        base += k
    return E,component

def bits(m):
    while m:
        b = m & -m
        yield b
        m ^= b

def standard(n,offset):
    C,_ = cycles((n,))
    h = (n-1)//2
    return [(u+offset,v+offset) for u,v in
            C+[(i,i+h) for i in range(1,h+1)]]

def witness(n,cyc,q):
    # The other two lobes make this a genuine order-26 whole-graph
    # query, not a local signature test mistaken for uncolorability.
    E = [(u+1,v+1) for u,v in cyc+q]
    E += standard(5,n+1)+standard(20-n,n+6)
    E += [(0,1),(0,n+1),(0,n+6)]
    assert len(E)==39 and len({tuple(sorted(e)) for e in E})==39
    I = [set() for _ in range(26)]
    for k,(u,v) in enumerate(E):
        I[u].add(k); I[v].add(k)
    assert all(len(a)==3 for a in I)
    N = [(I[u]|I[v])-{k} for k,(u,v) in enumerate(E)]
    def x(i,c): return 6*i+c+1
    with Solver(name='g4') as s:
        for i in range(39):
            xs = [x(i,c) for c in range(6)]
            s.add_clause(xs)
            for a,b in combinations(xs,2): s.add_clause([-a,-b])
            for j in N[i].union(*(N[h] for h in N[i])):
                if j<i:
                    for c in range(0 if j in N[i] else 2,6):
                        s.add_clause([-x(i,c),-x(j,c)])
        if not s.solve():
            raise RuntimeError(("UNRESTRICTED UNSAT, needs checked proof",E))
        # Prefer one witness reusable with either type of parent edge.
        # This is attempted only AFTER the unrestricted SAT decision.
        sig = [x(36,2),x(37,0),x(38,1)]
        sig += [-x(i,0) for i in I[1] if i!=36]
        hints = [x(i,0) for i in range(n,n+len(q))]
        favored = s.solve(assumptions=sig+hints)
        if not favored and not s.solve(assumptions=sig):
            raise RuntimeError(("dual witness failed, whole graph SAT",E))
        pos = set(s.get_model())
        C = [next(c for c in range(6) if x(i,c) in pos) for i in range(39)]
    # Independently inspect all same-color pairs in the original L(G).
    for i,j in combinations(range(39),2):
        if C[i]==C[j]:
            assert j not in N[i]
            if C[i]>=2: assert not N[i]&N[j]
    labs = [-1]*n
    for (u,v),c in zip(q,C[n:]): labs[u]=labs[v]=c
    return tuple(C[:n]+labs[1:]),favored

def compatible(n,cyc,P,w):
    # Check both local signatures from scratch. For an ordinary parent
    # stub colored 0 the port must additionally avoid hub strong color 2.
    # An ordinary-1 version follows by swapping the ordinary colors.
    sets = []
    for stub in (0,2):
        inc = [[] for _ in range(n)]
        for (u,v),c in zip(cyc,w): inc[u].append(c); inc[v].append(c)
        inc[0].append(stub)
        for i in range(1,n): inc[i].append(w[n+i-1])
        assert all(len(set(cs))==len(cs)==3 for cs in inc)
        S = [set(cs)-{0,1} for cs in inc]
        assert S[0]&{2} <= {stub}
        assert all(S[u]&S[v]<={c} for (u,v),c in zip(cyc,w))
        sets.append(sum(1<<j for j,(u,v) in enumerate(P)
                        if w[n+u-1]==w[n+v-1]
                        and S[u]&S[v]<={w[n+u-1]}))
    assert sets[0]==sets[1]
    return sets[0]

deadline = monotonic()+237
digest = sha256()
def face(shape):
    n = sum(shape)
    cyc,comp = cycles(shape)
    used = {tuple(sorted(e)) for e in cyc}
    P = [p for p in combinations(range(1,n),2) if p not in used]
    ix = {p:j for j,p in enumerate(P)}
    full = (1<<n)-2
    @cache
    def branch(m):
        u = (m&-m).bit_length()-1
        r = m^(1<<u)
        return [(ix[u,v.bit_length()-1],r^v) for v in bits(r)
                if (u,v.bit_length()-1) in ix]
    @cache
    def catalog(m):
        if not m: return 1,{}
        count,D = 0,{}
        for j,r in branch(m):
            t,B = catalog(r)
            if t:
                D[j] = D.get(j,0) | (((1<<t)-1)<<count)
                for k,z in B.items(): D[k] = D.get(k,0) | (z<<count)
                count += t
        return count,D
    nr,cols = catalog(full)
    live = (1<<nr)-1
    cuts = [a for a in range(1,1<<len(shape),2)
            if a!=(1<<len(shape))-1]
    cross = [sum(1<<h for h,a in enumerate(cuts)
                 if ((a>>comp[u])^(a>>comp[v]))&1) for u,v in P]
    for h in range(len(cuts)):
        z = 0
        for j,B in cols.items():
            if cross[j] & (1<<h): z |= B
        live &= z
    connected = live.bit_count()
    def unrank(m,t):
        if not m:
            assert t==0
            return []
        for j,r in branch(m):
            b = catalog(r)[0]
            if t<b: return [j]+unrank(r,t)
            t -= b
        raise AssertionError("rank")
    supporters = [0]*len(P)
    bank = pref = 0
    while live:
        if monotonic()>deadline:
            raise TimeoutError((shape,bank,live.bit_count(),connected))
        js = unrank(full,(live&-live).bit_length()-1)
        w,f = witness(n,cyc,[P[j] for j in js])
        good = compatible(n,cyc,P,w)
        assert all(good&(1<<j) for j in js)
        # One witness clause: at least one selected chord is incompatible.
        rem = 0
        for j,B in cols.items():
            if not (good&(1<<j)): rem |= B
        assert (live&rem)!=live
        live &= rem
        for b in bits(good): supporters[b.bit_length()-1] |= 1<<bank
        digest.update(bytes((len(shape),*shape,len(w),*w)))
        bank += 1
        pref += f
    # Independent exhaustion proof: branch from the LARGEST free vertex,
    # never consulting rank columns. Count all and only connected leaves;
    # every such leaf must still have a supporting checked witness.
    @cache
    def last(m):
        v = m.bit_length()-1
        r = m^(1<<v)
        return [(ix[u.bit_length()-1,v],r^u) for u in bits(r)
                if (u.bit_length()-1,v) in ix]
    def verify(m,alive,uncrossed):
        if not m:
            if uncrossed: return 0
            assert alive, ("uncovered connected pairing",shape)
            return 1
        return sum(verify(r,alive&supporters[j],uncrossed&~cross[j])
                   for j,r in last(m))
    assert verify(full,(1<<bank)-1,(1<<len(cuts))-1)==connected
    for f in (branch,catalog,last): f.cache_clear()
    return connected,bank,pref

sizes = {}
for n in (5,7,9,11,13,15):
    nc = nw = nh = ns = 0
    shapes = [(a,)+p for a in range(3,n+1) for p in partitions(n-a)]
    try:
        for shape in shapes:
            c,w,h = face(shape)
            nc += c; nw += w; nh += h; ns += 1
    except (TimeoutError, RuntimeError) as err:
        print("stopped:",err,"completed shapes at current size:",ns,
              "checked connected pairings:",nc,"witnesses:",nw,flush=True)
        break
    sizes[n] = nc
    print("lobe size, cycle templates, connected ranked pairings,"
          " checked dual witnesses, all-chords-0 preferred:",
          n,ns,nc,nw,nh,flush=True)
print("checked bank digest:",digest.hexdigest())
for a in sizes:
    for b in sizes:
        c = 25-a-b
        if a<=b<=c and c in sizes:
            print("exhausted decorated order-26 product",(a,b,c),
                  prod(sizes[k] for k in (a,b,c)))
```
