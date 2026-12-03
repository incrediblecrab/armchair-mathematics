```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter, defaultdict
from time import monotonic
import numpy as np

# Test whether the Clebsch SAT branch can be pruned without bounding the
# number of vertices of any given trace. Pin one actual low-trace vertex x.
# Three cops may use the 16 core vertices and x. The robber is given every
# locally compatible exterior type, even if those types cannot coexist.
# A cop win in this enlarged game is an exclusion, not a graph witness.
start = monotonic()
deadline = start + 265

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def packed(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

def unpack(m,n):
    return np.unpackbits(np.frombuffer(m.to_bytes((n+7)//8,"little"),dtype=np.uint8),
                         bitorder="little")[:n].astype(bool)

V = range(16)
dirs = [1,2,4,8,15]
B = [sum(1 << (u^d) for d in dirs) for u in V]
D = [a | (1 << u) for u,a in enumerate(B)]
ij = list(combinations(range(5),2))
ij3 = list(combinations(range(3),2))
forbid = defaultdict(set)
conditional = defaultdict(lambda: defaultdict(set))
for p in permutations(range(6)):
    if p[0] > p[-1]:
        continue
    E = set(tuple(sorted(e)) for e in zip(p,p[1:]))
    key = sum(1<<j for j,e in enumerate(ij) if e in E)
    forbid[key].add(sum(1<<i for i in range(5) if (i,5) in E))
    if (4,5) in E:
        k3 = sum(1<<j for j,e in enumerate(ij3) if e in E)
        tx,ty,tz = [sum(1<<i for i in range(3) if (i,v) in E) for v in (3,4,5)]
        conditional[k3,tx][ty+8*((3,4) in E)].add(tz+8*((3,5) in E))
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
assert N == 2415
high = {idx[x] for x in B+D}
arr = np.array(domain,dtype=np.int32)
col = [packed((arr>>v)&1) for v in V]
ALL = (1<<N)-1
gens = [[x^d for x in V] for d in dirs[:4]]
for i in range(4):
    image = dirs[:]
    image[i],image[i+1] = image[i+1],image[i]
    P = [0]*16
    for v in range(1,16):
        b = v & -v
        P[v] = P[v-b] ^ image[b.bit_length()-1]
    gens.append(P)
perms = [np.array([idx[sum(1<<p[v] for v in bits(m))] for m in domain]) for p in gens]
assert all(np.array_equal(s[s],np.arange(N)) for s in perms)

quads = []
place = [ij.index((i,4)) for i in range(4)]
expand = [sum(((m>>i)&1)<<place[i] for i in range(4)) for m in range(16)]
for Q in combinations(V,4):
    k = sum(((B[Q[i]]>>Q[j])&1)<<h for h,(i,j) in enumerate(ij) if j<4)
    masks = [ALL]
    for v in Q:
        masks = [m & ~col[v] for m in masks]+[m & col[v] for m in masks]
    quads.append((Q,k,masks))
M = np.zeros((2,N,N),dtype=bool)
orbits = {}
todo = set(range(N))
while todo:
    i = min(todo)
    x = domain[i]
    good = [ALL,ALL]
    for Q,k,masks in quads:
        t = sum(((x>>v)&1)<<j for j,v in enumerate(Q))
        for pat in forbid[k | expand[t]]:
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
assert M[1].sum()==5604785
print("distinct_nonempty_trace_orbits",len(orbits),
      "ordered_pair_compatibility_nonedges_and_edges",[int(m.sum()) for m in M],flush=True)

triples = [(Q,sum(((B[Q[i]]>>Q[j])&1)<<h for h,(i,j) in enumerate(ij3)))
           for Q in combinations(V,3)]

def arena(xi,pool,stationary):
    x = domain[xi]
    actual = [B[i] | (((x>>i)&1)<<16) for i in V]+[x]
    choices = [(j,b) for j in sorted(pool) for b in ((0,) if stationary else (0,1))
               if M[b,xi,j]]
    n = len(choices)
    inds = np.array([j for j,b in choices],dtype=int)
    flags = np.array([b for j,b in choices],dtype=np.uint8)
    local = [packed((arr[inds]>>v)&1) for v in V]+[packed(flags)]
    nz = (1<<n)-1
    # y,z can be adjacent only if no three core vertices together with
    # x,y,z form P6. This also distinguishes the two possible links to x.
    ext = [packed(row) for row in M[1][np.ix_(inds,inds)]]
    for Q,k in triples:
        pat = sum(((x>>v)&1)<<j for j,v in enumerate(Q))
        rules = conditional.get((k,pat))
        if not rules:
            continue
        masks = [nz]
        for v in (*Q,16):
            masks = [m & ~local[v] for m in masks]+[m & local[v] for m in masks]
        for a,bs in rules.items():
            drop = 0
            for b in bs:
                drop |= masks[b]
            if drop:
                keep = ~drop
                for j in bits(masks[a]):
                    ext[j] &= keep
    R = [(1<<i) | d | (local[i]<<17) for i,d in enumerate(actual)]
    for i,(j,b) in enumerate(choices):
        R.append(domain[j] | (b<<16) | ((ext[i] | (1<<i))<<17))
    allow = (1<<len(R))-1
    if stationary:
        allow &= ~R[16]
    return actual,R,allow

def upper_game(xi,pool,stationary):
    actual,R,allow = arena(xi,pool,stationary)
    k = 2 if stationary else 3
    cop = list(combinations_with_replacement(range(17),k))
    idxc = {c:j for j,c in enumerate(cop)}
    neigh = [list(bits(a | (1<<i))) for i,a in enumerate(actual)]
    opts = [tuple({idxc[tuple(sorted(t))] for t in product(*(neigh[v] for v in c))})
            for c in cop]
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
            return True,cop[E.index(0)],hist,len(R)
        cache = {}
        for m in set(E):
            res = 0
            for v in bits(m):
                res |= R[v]
            cache[m] = res
        reply = [cache[m] for m in E]
        F = []
        for m,js in zip(E,opts):
            for j in js:
                m &= reply[j]
                if not m:
                    break
            F.append(m)
        if F == E:
            return False,None,hist,len(R)
        E = F

# In the first class x is the only low vertex; in the second its trace
# can occur arbitrarily often; in the third any traces in its orbit may
# occur, with unbounded multiplicities. All 32 high traces are allowed
# throughout. No restrictions on bank edges beyond necessary P6 cuts.
lowreps = [i for i in orbits if i not in high]
for mode in ("one_low_vertex","one_low_trace","one_low_orbit","all_nonempty_traces"):
    summary = Counter()
    witnesses = []
    unresolved = []
    for i in lowreps:
        if monotonic()>deadline:
            break
        pool = (high if mode=="one_low_vertex" else high|{i} if mode=="one_low_trace"
                else high|orbits[i] if mode=="one_low_orbit" else set(range(N)))
        won,c,h,nr = upper_game(i,pool,True)
        strategy = "stationary"
        if not won and mode!="all_nonempty_traces":
            won,c,h,nr = upper_game(i,pool,False)
            strategy = "mobile"
        if won:
            summary[strategy+"_wins"] += 1
            witnesses.append((domain[i],strategy,c,len(h)-1))
        else:
            summary["abstract_evasion_only"] += 1
            unresolved.append((domain[i],nr,h[-1]))
    print("BRANCH",mode,"completed_orbits",sum(summary.values()),"of",len(lowreps),
          "result",dict(summary),"winning_(trace_mask,mode,opening,round)",witnesses,
          "unresolved_(trace_mask,locations,(states,openings))",unresolved,
          "seconds",round(monotonic()-start,2),flush=True)
    if monotonic()>deadline:
        print("TIME_BUDGET; untested orbits not excluded",flush=True)
        break
```
