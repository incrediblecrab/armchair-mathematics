```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import defaultdict, Counter
from time import monotonic
import numpy as np

# Peel trace orbits from the induced-Clebsch branch. If a pinned vertex
# gives three cops a win even with every currently allowed robber type
# available, no counterexample in this branch contains its orbit.
begin = monotonic()
deadline = begin + 255

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def pack(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

def unpack(m,n):
    return np.unpackbits(np.frombuffer(m.to_bytes((n+7)//8,"little"),dtype=np.uint8),
                         bitorder="little")[:n].astype(bool)

V = range(16)
dirs = [1,2,4,8,15]
B = [sum(1 << (u^d) for d in dirs) for u in V]
D = [a|(1<<i) for i,a in enumerate(B)]
ij = list(combinations(range(5),2))
ij3 = list(combinations(range(3),2))
forbid = defaultdict(set)
cond = defaultdict(lambda:defaultdict(set))
for p in permutations(range(6)):
    if p[0] > p[-1]:
        continue
    E = {tuple(sorted(ab)) for ab in zip(p,p[1:])}
    key = sum(1<<j for j,e in enumerate(ij) if e in E)
    forbid[key].add(sum(1<<i for i in range(5) if (i,5) in E))
    if (4,5) in E:
        k = sum(1<<j for j,e in enumerate(ij3) if e in E)
        x,y,z = [sum(1<<i for i in range(3) if (i,a) in E) for a in (3,4,5)]
        cond[k,x][y+8*((3,4) in E)].add(z+8*((3,5) in E))
valid = np.ones((2,)*16,dtype=bool)
for T in combinations(V,5):
    key = sum(((B[T[i]]>>T[j])&1)<<h for h,(i,j) in enumerate(ij))
    for pat in forbid[key]:
        sl = [slice(None)]*16
        for j,v in enumerate(T):
            sl[15-v] = pat>>j & 1
        valid[tuple(sl)] = False
domain = [int(x) for x in np.flatnonzero(valid.ravel()) if x]
N = len(domain)
idx = {x:i for i,x in enumerate(domain)}
assert N==2415
arr = np.array(domain,dtype=np.int32)
col = [pack((arr>>v)&1) for v in V]
ALL = (1<<N)-1
gens = [[x^d for x in V] for d in dirs[:4]]
for i in range(4):
    image = dirs[:]
    image[i],image[i+1] = image[i+1],image[i]
    p = [0]*16
    for v in range(1,16):
        b = v & -v
        p[v] = p[v-b]^image[b.bit_length()-1]
    gens.append(p)
perms = [np.array([idx[sum(1<<p[v] for v in bits(m))] for m in domain]) for p in gens]
assert all(np.array_equal(s[s],np.arange(N)) for s in perms)

def split(mask, columns):
    masks = [mask]
    for c in columns:
        masks = [m & ~c for m in masks]+[m & c for m in masks]
    return masks

quads = []
place = [ij.index((i,4)) for i in range(4)]
expand = [sum(((m>>i)&1)<<place[i] for i in range(4)) for m in range(16)]
for Q in combinations(V,4):
    key = sum(((B[Q[i]]>>Q[j])&1)<<h for h,(i,j) in enumerate(ij) if j<4)
    quads.append((Q,key,split(ALL,[col[v] for v in Q])))
M = np.zeros((2,N,N),dtype=bool)
orbits = {}
todo = set(range(N))
while todo:
    i = min(todo)
    x = domain[i]
    good = [ALL,ALL]
    for Q,k,masks in quads:
        t = sum(((x>>v)&1)<<j for j,v in enumerate(Q))
        for pat in forbid[k|expand[t]]:
            good[pat>>4] &= ~masks[pat&15]
    for b in (0,1):
        M[b,i] = unpack(good[b],N)
    q = [i]
    used = {i}
    for t in q:
        for s in perms:
            j = int(s[t])
            if j not in used:
                used.add(j)
                q.append(j)
                M[:,j] = M[:,t][:,s]
    orbits[i] = used
    todo -= used
assert all(np.array_equal(m,m.T) for m in M)
assert [int(a.sum()) for a in M]==[1059071,5604785]
triples = [(Q,sum(((B[Q[i]]>>Q[j])&1)<<h for h,(i,j) in enumerate(ij3)))
           for Q in combinations(V,3)]
high = {i for i in orbits if domain[i] in B+D}
low = set(orbits)-high
assert len(high)==2 and len(low)==19

def arena(xi,support,stationary):
    x = domain[xi]
    pool = sorted(set.union(*(orbits[i] for i in support)))
    actual = [B[i] | (((x>>i)&1)<<16) for i in V]+[x]
    choices = [(j,b) for j in pool for b in ((0,) if stationary else (0,1)) if M[b,xi,j]]
    n = len(choices)
    inds = np.array([j for j,b in choices],dtype=int)
    flags = np.array([b for j,b in choices],dtype=np.uint8)
    local = [pack((arr[inds]>>v)&1) for v in V]+[pack(flags)]
    nz = (1<<n)-1
    ext = [pack(row) for row in M[1][np.ix_(inds,inds)]]
    for Q,k in triples:
        t = sum(((x>>v)&1)<<j for j,v in enumerate(Q))
        rules = cond.get((k,t))
        if not rules:
            continue
        masks = split(nz,[local[v] for v in (*Q,16)])
        for a,bs in rules.items():
            drop = 0
            for b in bs:
                drop |= masks[b]
            if drop:
                keep = ~drop
                for j in bits(masks[a]):
                    ext[j] &= keep
    R = [(1<<i)|d|(local[i]<<17) for i,d in enumerate(actual)]
    R += [domain[j]|(b<<16)|((ext[h]|(1<<h))<<17) for h,(j,b) in enumerate(choices)]
    allow = (1<<len(R))-1
    if stationary:
        allow &= ~R[16]
    return actual,R,allow

move_cache = {}
def game(actual,R,allow,k):
    key = (tuple(actual),k)
    if key not in move_cache:
        cop = list(combinations_with_replacement(range(len(actual)),k))
        ci = {c:j for j,c in enumerate(cop)}
        nb = [list(bits(a|(1<<i))) for i,a in enumerate(actual)]
        moves = [tuple(sorted({ci[tuple(sorted(t))] for t in product(*(nb[i] for i in c))}))
                 for c in cop]
        move_cache[key] = cop,moves
    cop,moves = move_cache[key]
    E = []
    for c in cop:
        safe = allow
        for v in c:
            safe &= ~R[v]
        E.append(safe)
    hist = []
    while True:
        hist.append((sum(x.bit_count() for x in E),sum(map(bool,E))))
        if 0 in E:
            return cop[E.index(0)],hist
        expand = {}
        for m in set(E):
            z = 0
            for v in bits(m):
                z |= R[v]
            expand[m] = z
        reply = [expand[m] for m in E]
        F = []
        for m,js in zip(E,moves):
            for j in js:
                m &= reply[j]
                if not m:
                    break
            F.append(m)
        if E==F:
            return None,hist
        E = F

# Independent upper game for high types only. It also covers the core
# alone. Copies of either open- or closed-neighborhood type may coexist.
hi = sorted(set.union(*(orbits[i] for i in high)))
hcols = [pack((arr[hi]>>v)&1) for v in V]
Rhi = [d|(c<<16) for d,c in zip(D,hcols)]
Rhi += [domain[i]|((pack(M[1,i,hi])|(1<<j))<<16) for j,i in enumerate(hi)]
c,h = game(B,Rhi,(1<<len(Rhi))-1,3)
print("HIGH_ONLY_CORE_COPS",c,"(states,openings)",h,flush=True)

# A certified win for an orbit on U also certifies it on every subset
# of U containing that orbit. A fixed point on this abstract arena is
# *not* passed off as a graph evasion certificate.
proven = defaultdict(list)
failed = defaultdict(list)
def test(i,support):
    S = frozenset(support)
    for T,cert in proven[i]:
        if S<=T:
            return cert
    if any(T<=S for T in failed[i]):
        return None
    for stationary,k in [(True,2),(False,3)]:
        actual,R,allow = arena(i,S,stationary)
        c,h = game(actual,R,allow,k)
        if c is not None:
            cert = ("guarded" if stationary else "mobile",c,len(h)-1,len(R))
            proven[i].append((S,cert))
            return cert
    failed[i].append(S)
    return None

class Budget(Exception):
    pass

def peel(support,verbose=False):
    support = set(support)
    while support:
        changed = False
        for i in sorted(support,key=lambda i:(i in high,domain[i])):
            if monotonic()>deadline:
                raise Budget
            cert = test(i,support)
            if cert is not None:
                if verbose:
                    print("PEEL",len(support),"trace",domain[i],"orbit",len(orbits[i]),
                          "mode_opening_round_locations",cert,flush=True)
                support.remove(i)
                changed = True
        if not (support-high) and c is not None:
            if verbose:
                print("remaining_high_types_excluded_by_core_only_game",flush=True)
            return frozenset()
        if not changed:
            break
    return frozenset(support)

try:
    left = peel(orbits,True)
    print("ALL_NONEMPTY_TRACE_PEEL_FINAL","remaining_trace_orbits",
          [(domain[i],len(orbits[i])) for i in sorted(left)],
          "excluded_all_dominating_Clebsch_extensions",not left,flush=True)
    if left:
        # Distinguish an obstruction of the relaxation from an actual
        # counterexample; minimize its orbit support in two orders.
        for reverse in (False,True):
            minimal = left
            for i in sorted(left,reverse=reverse):
                if i not in minimal:
                    continue
                small = peel(minimal-{i})
                if small:
                    minimal = small
            print("IRREDUCIBLE_UPPER_GAME_SUPPORT",reverse,
                  [(domain[i],len(orbits[i])) for i in sorted(minimal)],flush=True)
except Budget:
    print("TIMEOUT; only printed peel certificates are established",flush=True)
print("seconds",round(monotonic()-begin,2))
```
