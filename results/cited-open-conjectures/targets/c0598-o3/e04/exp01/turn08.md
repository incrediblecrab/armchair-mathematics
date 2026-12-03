```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter, defaultdict
from time import monotonic
from pysat.solvers import Minisat22
import numpy as np

# A branch of the same hole/P5 search: a dominating induced P4.
# Domination number >=4 forces a private neighbor for each of its four
# vertices. Enumerate the resulting eight-vertex anchors by SAT. There
# is no bound on the number of unpinned vertices in the game relaxation.
start = monotonic()
deadline = start + 235

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def pack(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

def join(A,u,v):
    A[u] |= 1<<v
    A[v] |= 1<<u

def path(A,k,allowed=None):
    if allowed is None:
        allowed = (1<<len(A))-1
    def ext(p,avail):
        if len(p)==k:
            if p[0]<p[-1]:
                yield p
            return
        u = p[-1]
        for v in bits(A[u]&avail):
            yield from ext(p+(v,),avail&~A[u]&~(1<<v))
    for u in bits(allowed):
        yield from ext((u,),allowed&~(1<<u))

def hole(A,S):
    if S.bit_count()<4:
        return False
    # In a chordal graph every nonempty induced subgraph has a
    # simplicial vertex. Perfect elimination is an exact hole test.
    while S:
        for v in bits(S):
            nb = A[v]&S
            if all(nb & ~(A[w]|(1<<w)) == 0 for w in bits(nb)):
                S ^= 1<<v
                break
        else:
            return True
    return False

ij = list(combinations(range(5),2))
forbid = defaultdict(set)
for p in permutations(range(6)):
    if p[0]<p[-1]:
        es = {tuple(sorted(ab)) for ab in zip(p,p[1:])}
        k = sum(1<<j for j,ab in enumerate(ij) if ab in es)
        forbid[k].add(sum(1<<j for j in range(5) if (j,5) in es))
assert sum(map(len,forbid.values()))==360
place = [ij.index((i,4)) for i in range(4)]
expand = [sum(((m>>i)&1)<<place[i] for i in range(4)) for m in range(16)]

def project(m,T):
    return sum(((m>>v)&1)<<i for i,v in enumerate(T))

def arena(A):
    n = len(A)
    masks = np.arange(1<<n,dtype=np.int32)
    valid = (masks & 15)!=0
    for T in combinations(range(n),5):
        k = sum(((A[T[i]]>>T[j])&1)<<h for h,(i,j) in enumerate(ij))
        pats = forbid.get(k)
        if pats:
            vals = sum(((masks>>v)&1)<<i for i,v in enumerate(T))
            for p in pats:
                valid &= vals!=p
    dom = list(map(int,masks[valid]))
    arr = masks[valid]
    N = len(dom)
    ALL = (1<<N)-1
    cols = [pack((arr>>v)&1) for v in range(n)]
    # bit j of row i: two distinct extra vertices of these types can
    # be adjacent without forming P6 with four anchor vertices.
    adj = [ALL]*N
    for Q in combinations(range(n),4):
        k = sum(((A[Q[i]]>>Q[j])&1)<<h for h,(i,j) in enumerate(ij) if j<4)
        sub = [ALL]
        for v in Q:
            sub = [m&~cols[v] for m in sub]+[m&cols[v] for m in sub]
        for t in range(16):
            if not sub[t]:
                continue
            drop = 0
            for z in forbid.get(k|expand[t],()):
                if z&16:
                    drop |= sub[z&15]
            if drop:
                keep = ~drop
                for j in bits(sub[t]):
                    adj[j] &= keep
    R = [a|(1<<i)|(cols[i]<<n) for i,a in enumerate(A)]
    R += [m|((adj[j]|(1<<j))<<n) for j,m in enumerate(dom)]
    return dom,R

def game(A,R):
    n = len(A)
    cop = list(combinations_with_replacement(range(n),3))
    ci = {c:j for j,c in enumerate(cop)}
    nb = [tuple(bits(a|(1<<i))) for i,a in enumerate(A)]
    opts = [tuple({ci[tuple(sorted(t))] for t in product(nb[u],nb[v],nb[w])})
            for u,v,w in cop]
    full = (1<<len(R))-1
    E = [full&~(R[u]|R[v]|R[w]) for u,v,w in cop]
    h = []
    while True:
        h.append((sum(x.bit_count() for x in E),sum(map(bool,E))))
        if 0 in E:
            return cop[E.index(0)],h
        cache = {}
        for m in set(E):
            z = 0
            for r in bits(m):
                z |= R[r]
            cache[m] = z
        rep = [cache[m] for m in E]
        F = []
        for m,js in zip(E,opts):
            for j in js:
                m &= rep[j]
                if not m:
                    break
            F.append(m)
        if E==F:
            return None,h
        E = F

def forced_witness(A,dom):
    n = len(A)
    full = (1<<n)-1
    D = [a|(1<<u) for u,a in enumerate(A)]
    choices = []
    for k in (3,2,1):
        for g in combinations(range(n),k):
            outside = full
            for u in g:
                outside &= ~D[u]
            missing = (not outside if k==3 else not hole(A,outside) if k==2
                       else next(path(A,5,outside),None) is None)
            if missing:
                m = sum(1<<u for u in g)
                xs = [x for x in dom if not x&m]
                choices.append((len(xs),-k,g,xs))
    return min(choices) if choices else None

def append(A,m):
    n = len(A)
    return [a|(((m>>u)&1)<<n) for u,a in enumerate(A)]+[m]

base = [0]*8
for i in range(3):
    join(base,i,i+1)
for i in range(4):
    join(base,i,i+4)
free = list(combinations(range(4,8),2))
var = {p:i+1 for i,p in enumerate(free)}
rev = {i:3-i if i<4 else 11-i for i in range(8)}
anchors = []
labelled = cuts = 0
with Minisat22() as s:
    for z in var.values():
        s.add_clause([z,-z])
    while s.solve():
        model = s.get_model()
        A = base[:]
        positive = {p for p in free if model[var[p]-1]>0}
        for u,v in positive:
            join(A,u,v)
        paths6 = list(path(A,6))
        if paths6:
            for p in paths6:
                on = set(p)
                s.add_clause([-z if e in positive else z for e,z in var.items()
                              if e[0] in on and e[1] in on])
            cuts += len(paths6)
            continue
        refl = {tuple(sorted((rev[u],rev[v]))) for u,v in positive}
        orbit = {frozenset(positive),frozenset(refl)}
        labelled += len(orbit)
        for es in orbit:
            s.add_clause([-z if p in es else z for p,z in var.items()])
        assert (4,7) in positive
        anchors.append((sum(1<<i for i,e in enumerate(free) if e in positive),A))
print("DOMINATING_P4_PRIVATE_ANCHORS","six_free_edges",free,"P6_cuts",cuts,
      "exhausted_labelled",labelled,"reversal_orbits",len(anchors),flush=True)

counts = Counter()
rootinfo = {}
def test(A):
    dom,R = arena(A)
    c,h = game(A,R)
    counts[len(A),"arenas"] += 1
    if c is not None:
        counts[len(A),"cop_win"] += 1
        return True,("cop_win",c,len(h)-1,len(dom)),None
    w = forced_witness(A,dom)
    if w is not None and not w[0]:
        counts[len(A),"no_required_witness"] += 1
        return True,("no_witness",w[2]),None
    return False,("upper_game_only",len(dom),h[-1]),w

for code,A in sorted(anchors):
    done,info,w = test(A)
    rootinfo[code] = (done,w)
    print("ANCHOR",code,info,"cheapest_required_new_trace",
          (w[0],w[2]) if w is not None else None,flush=True)

# Exact case splits: if a required witness is absent among the pins,
# some unpinned vertex of the object must avoid all those guards. Try
# all of its P6-compatible traces. A closed branch is order-independent.
todo = []
for code,A in anchors:
    done,w = rootinfo[code]
    if not done and w:
        todo.append((w[0],code,A,w))
closed_anchors = []
remaining = []
for width,code,A,w in sorted(todo):
    if monotonic()>deadline or width>35:
        remaining.append((code,"not_split",width))
        continue
    unresolved = []
    tested = 0
    for m in w[3]:
        if monotonic()>deadline:
            break
        done,info,w2 = test(append(A,m))
        tested += 1
        if not done:
            unresolved.append((m,w2[0] if w2 else None,w2[2] if w2 else None))
    if tested==width and not unresolved:
        closed_anchors.append(code)
    else:
        remaining.append((code,width-tested,unresolved))
    print("ANCHOR_SPLIT",code,"tested",tested,"of",width,
          "open_child_count",len(unresolved),"first_open_children",unresolved[:3],flush=True)

direct = sorted(c for c,(done,w) in rootinfo.items() if done)
print("SUMMARY","directly_closed_anchor_codes",direct,"closed_by_split",closed_anchors,
      "remaining_codes",sorted(set(rootinfo)-set(direct)-set(closed_anchors)),
      "arena_counts",dict(counts),"seconds",round(monotonic()-start,2),
      "abstract_evasion_does_not_certify_an_actual_graph")
```
