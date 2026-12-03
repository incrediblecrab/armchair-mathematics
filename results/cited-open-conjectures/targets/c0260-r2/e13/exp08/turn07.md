```python
from itertools import combinations, permutations
from collections import Counter
from functools import cache
from hashlib import sha256
from math import factorial
from pysat.solvers import Solver

# Exhaust the missing part of the 13+13 face. The structural matching is
# (1,2),(3,4),...,(11,12) on each cycle, exposing local vertex 0 on each.
# A clean free port has exactly one incident strong color. Its mate then
# faces only one ban. Test whether the exceptional chord masks can accept
# EVERY vector of such bans, not merely those seen on selected graphs.
n = 13
C = [(i,(i+1)%n) for i in range(n)]
P = [e for e in combinations(range(n),2)
     if e not in {tuple(sorted(a)) for a in C}]
ix = {e:i for i,e in enumerate(P)}
def partial(vs):
    if not vs:
        yield ()
        return
    u,*rest = vs
    yield from partial(rest)
    for k,v in enumerate(rest):
        if (u,v) in ix:
            for tail in partial(rest[:k]+rest[k+1:]):
                yield (ix[u,v],)+tail

D = [tuple((a+s*i)%n for i in range(n)) for a in range(n) for s in (1,-1)]
EP = [[ix[tuple(sorted((d[u],d[v])))] for u,v in P] for d in D]
todo = set(partial(list(range(n))))
raw = Counter(map(len,todo))
rows = []
while todo:
    q = todo.pop()
    orb = {tuple(sorted(f[j] for j in q)) for f in EP}
    todo.difference_update(orb)
    rows.append((min(orb),len(orb)))
rows.sort(key=lambda t:(len(t[0]),t[0]))
Q = [q for q,_ in rows]
U = [tuple(sorted(set(range(n))-{u for j in q for u in P[j]})) for q in Q]
R = len(Q)
qc = [0]*len(P)
fc = [0]*n
for j,(q,ports) in enumerate(zip(Q,U)):
    for a in q: qc[a] |= 1<<j
    for i in ports: fc[i] |= 1<<j

def bits(m):
    while m:
        b = m&-m
        yield b.bit_length()-1
        m ^= b

def whole_edges(q,ports):
    rot = lambda i: 13+(i+1)%13
    base = C+[P[j] for j in q]
    return base+[(rot(u),rot(v)) for u,v in base]+[(u,rot(u)) for u in ports]

def line_neighborhoods(E):
    I = [set() for _ in range(26)]
    for j,(u,v) in enumerate(E):
        I[u].add(j); I[v].add(j)
    assert len(set(tuple(sorted(e)) for e in E))==len(E)==39
    assert all(len(s)==3 for s in I)
    return [(I[u]|I[v])-{j} for j,(u,v) in enumerate(E)]

@cache
def unrestricted(j):
    E = whole_edges(Q[j],U[j])
    N = line_neighborhoods(E)
    with Solver(name='g4') as s:
        for i in range(39):
            vs = [6*i+c+1 for c in range(6)]
            s.add_clause(vs)
            for a,b in combinations(vs,2): s.add_clause([-a,-b])
            for h in N[i].union(*(N[v] for v in N[i])):
                if h<i:
                    for c in range(0 if h in N[i] else 2,6):
                        s.add_clause([-vs[c],-(6*h+c+1)])
        if not s.solve(): raise RuntimeError(("whole-graph UNSAT needs proof",E))
        model = set(s.get_model())
        col = [next(c for c in range(6) if 6*i+c+1 in model) for i in range(39)]
        for a,b in combinations(range(39),2):
            if col[a]==col[b]:
                assert b not in N[a] and (col[a]<2 or not (N[a]&N[b]))
    return True

def x(i,c): return 5*i+c
def chord(a): return 66+a
def port(i): return 66+len(P)+i
def solver(mode):
    s = Solver(name='g4')
    for i in range(n):
        vs = [x(i,c) for c in range(1,6)]
        s.add_clause(vs)
        for a,b in combinations(vs,2): s.add_clause([-a,-b])
        for c in range(1,6):
            s.add_clause([-x(i,c),-x((i+1)%n,c)])
            if c>=2: s.add_clause([-x(i,c),-x((i+2)%n,c)])
        if mode=='clean':
            s.add_clause([-port(i),x(i,1),x((i-1)%n,1)])
        if mode=='two':
            for h in (i,(i-1)%n):
                for c in (4,5): s.add_clause([-port(i),-x(h,c)])
    for a,(u,v) in enumerate(P):
        for h in (u,(u-1)%n):
            for i in (v,(v-1)%n):
                for c in range(2,6): s.add_clause([-chord(a),-x(h,c),-x(i,c)])
    return s

def word(s):
    model = set(s.get_model())
    return tuple(next(c for c in range(1,6) if x(i,c) in model) for i in range(n))
def inspect(w):
    assert len(w)==n and all(1<=c<=5 for c in w)
    assert all(w[i]!=w[(i+1)%n] and (w[i]==1 or w[i]!=w[(i+2)%n])
               for i in range(n))
    return [set((w[(i-1)%n],w[i]))-{1} for i in range(n)]
def transport(w,d):
    v = [0]*n
    for i,c in enumerate(w):
        a,b = d[i],d[(i+1)%n]
        v[a if (a+1)%n==b else b] = c
    return tuple(v)

digest = sha256()
def classify(mode,indices):
    live = sum(1<<j for j in indices)
    out = {}
    seeds = misses = 0
    with solver(mode) as s:
        while live:
            k = (live&-live).bit_length()-1
            assert unrestricted(k)
            if not s.solve(assumptions=[chord(a) for a in Q[k]]+[port(i) for i in U[k]]):
                # Failure of a restricted signature does NOT exclude its graph.
                live ^= 1<<k
                misses += 1
                continue
            w = word(s)
            S = inspect(w)
            bq = [a for a,(u,v) in enumerate(P) if S[u]&S[v]]
            bf = [i for i in range(n) if
                  (len(S[i])!=1 if mode=='clean' else not S[i]<={2,3})]
            assert not set(Q[k]).intersection(bq) and not set(U[k]).intersection(bf)
            for d,f in zip(D,EP):
                bad = 0
                for a in bq: bad |= qc[f[a]]
                for i in bf: bad |= fc[d[i]]
                hit = live&~bad
                if hit:
                    v = transport(w,d)
                    for j in bits(hit): out[j] = v
                    live ^= hit
            assert not live&(1<<k)
            seeds += 1
    # Replay every representative's transported certificate directly.
    for j,v in sorted(out.items()):
        S = inspect(v)
        assert all(not S[P[a][0]]&S[P[a][1]] for a in Q[j])
        assert all(len(S[i])==1 if mode=='clean' else S[i]<={2,3} for i in U[j])
        digest.update(mode.encode()+j.to_bytes(2,'big')+bytes(v))
    print(mode,"seed words",seeds,"certified representatives",len(out),
          "no witness in this pass",misses,flush=True)
    return out

two = classify('two',range(R))
exceptional = sorted(set(range(R))-two.keys())
sizes = {len(Q[j]) for j in exceptional}
clean = classify('clean',[j for j in range(R) if len(Q[j]) in sizes])
assert all(j in clean for j in range(R) if len(Q[j]) in sizes)

@cache
def columns(h):
    # Rank a ban vector in base 4, least significant digit at port 0.
    count = 4**h
    full = (1<<count)-1
    cols = []
    for i in range(h):
        run = 4**i
        pattern = (full//((1<<(4*run))-1))*((1<<run)-1)
        row = tuple(pattern<<(c*run) for c in range(4))
        assert sum(row)==full and all(z.bit_count()==count//4 for z in row)
        cols.append(row)
    return full,cols

stats = Counter()
example = None
with solver('extend') as s:
    for j in exceptional:
        ports = U[j]; h = len(ports)
        universe,cols = columns(h)
        live = universe
        bank = []
        seeds = 0
        while live:
            rank = (live&-live).bit_length()-1
            ban = [2+((rank>>(2*t))&3) for t in range(h)]
            hy = [chord(a) for a in Q[j]]+[-x(k,c) for i,c in zip(ports,ban)
                                            for k in ((i-1)%n,i)]
            if not s.solve(assumptions=hy):
                raise RuntimeError(("one-ban extension failed, NOT graph UNSAT",
                                    [P[a] for a in Q[j]],list(zip(ports,ban))))
            w = word(s)
            for perm in permutations(range(2,6)):
                v = tuple(1 if c==1 else perm[c-2] for c in w)
                S = inspect(v)
                assert all(not S[P[a][0]]&S[P[a][1]] for a in Q[j])
                bad = 0
                for t,i in enumerate(ports):
                    for c in S[i]: bad |= cols[t][c-2]
                hit = live&~bad
                if hit:
                    bank.append(v)
                    digest.update(b'E'+j.to_bytes(2,'big')+bytes(v))
                    live ^= hit
            assert not (live>>rank)&1
            seeds += 1
        # Independent coverage proof. Enumerate bans in reverse port order
        # using only the words, without packed ranks, columns, or SAT.
        supp = [[0]*4 for _ in ports]
        for k,v in enumerate(bank):
            for t,i in enumerate(ports):
                for b in range(4):
                    if v[i]!=b+2 and v[(i-1)%n]!=b+2: supp[t][b] |= 1<<k
        @cache
        def verify(t,alive):
            assert alive, ("uncovered ban prefix",j,t)
            if t<0: return 1
            return sum(verify(t-1,alive&z) for z in supp[t])
        checked = verify(h-1,(1<<len(bank))-1)
        verify.cache_clear()
        assert checked==4**h
        r = len(Q[j])
        for key,val in [('masks',1),('seeds',seeds),('words',len(bank)),('bans',checked)]:
            stats[r,key] += val
        if example is None:
            # Put this exceptional mask on BOTH sides. Shift the cross
            # matching by one port, so the two exposed zeros never join.
            pairs = list(zip(ports,ports[1:]+ports[:1]))
            left = clean[j]; A = inspect(left)
            right = next(v for v in bank if all(not A[u]&inspect(v)[y] for u,y in pairs))
            q = [P[a] for a in Q[j]]
            E = C+[(u+13,v+13) for u,v in C]+q+[(u+13,v+13) for u,v in q]
            E += [(u,13+y) for u,y in pairs]
            colors = left+right+(0,)*(39-26)
            N = line_neighborhoods(E)
            mins = [99]*6
            for i in range(39):
                seen = {i}; frontier = {i}; dist = 0
                while frontier:
                    dist += 1
                    frontier = set().union(*(N[k] for k in frontier))-seen
                    seen |= frontier
                    if any(colors[k]==colors[i] for k in frontier):
                        mins[colors[i]] = min(mins[colors[i]],dist)
                        break
            assert all(d>=(2 if c<2 else 3) for c,d in enumerate(mins))
            example = (q,pairs,''.join(map(str,left)),''.join(map(str,right)),mins)

total = original = newly = 0
for r,count in sorted(raw.items()):
    h = n-2*r
    ex = sum(rows[j][1] for j in exceptional if len(Q[j])==r)
    assert sum(w for q,w in rows if len(q)==r)==count
    if ex:
        assert stats[r,'masks'] and all(j in clean for j in range(R) if len(Q[j])==r)
        print("chords/side",r,"exceptional reps / seed words / permuted words /"
              " checked one-ban vectors:",
              *(stats[r,k] for k in ('masks','seeds','words','bans')),flush=True)
    # Both sides have r chords. If both have width 2, permute palettes
    # disjointly. Otherwise use a clean word opposite an exceptional side,
    # and select its extension using the bans pulled through the bijection.
    allr = count**2*factorial(h)
    assert allr*(169-h)%169==0
    total += allr
    original += allr*(169-h)//169
    newly += (count**2-(count-ex)**2)*factorial(h)*(169-h)//169
print("whole 13+13 face: all pairings",total,"with exposed-exposed excluded",original,
      "outside the both-width-two shortcut",newly,
      "unrestricted whole pivots",unrestricted.cache_info().currsize)
print("explicit exceptional/exceptional example: local chords on each side,"
      " local cross pairs, cycle words (all noncycle edges 0), class minima:",example)
print("checked witness digest",digest.hexdigest())
```
