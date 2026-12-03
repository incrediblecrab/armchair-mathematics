```python
from itertools import product, permutations, combinations, combinations_with_replacement
from collections import Counter
from functools import lru_cache
import hashlib
import numpy as np
from pysat.solvers import Solver

banks = range(4)
pairs = list(combinations_with_replacement(banks, 2))
cross = list(combinations(banks, 2))
def key(i, j):
    return pairs.index((min(i,j), max(i,j)))
def var(i, j, s):
    return 1 + 6*key(i,j) + s
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b
def packed(a):
    return int.from_bytes(np.packbits(a, bitorder="little").tobytes(), "little")

enc = {0:0, 1:1, 2:2, 4:3, 8:4, 15:5}
def raw(d):
    v = np.array(list(product(range(3), repeat=d)), dtype=np.int16)
    u,w = np.repeat(v,len(v),0), np.tile(v,(len(v),1))
    p = np.stack((u,(u+w)%3,(u+2*w)%3,w), axis=1)
    return (((p[:,None] == p[None,:]).all(axis=-1)) @
            np.array([1,2,4,8],dtype=np.uint8)).astype(np.uint8)

R1 = raw(1)
scalar = {(int(R1[0,x]),int(R1[0,y]),int(R1[x,y]))
          for x,y in product(range(9),repeat=2)}
stable = scalar.copy()
while True:
    nxt = {(a&x,b&y,c&z) for a,b,c in stable for x,y,z in scalar}
    assert stable <= nxt
    if nxt == stable: break
    stable = nxt

# Verify that each slope permutation used for adding symmetric clauses
# actually comes from a linear coordinate change over F_3.
def scalar_sig(x,y):
    return enc[sum(1<<s for s,p in enumerate((x,x+y,x+2*y,y)) if p%3==0)]
kernel_reps = [next((u,v) for u,v in product(range(3),repeat=2)
                    if scalar_sig(u,v)==s) for s in range(1,5)]
slope_maps = sorted({(0,*(scalar_sig(a*u+b*v,c*u+d*v) for u,v in kernel_reps),5)
                     for a,b,c,d in product(range(3),repeat=4) if (a*d-b*c)%3})
assert len(slope_maps)==24
actions = [[0]+[var(p[i],p[j],q[s]) for i,j in pairs for s in range(6)]
           for p in permutations(banks) for q in slope_maps]

def graph_factory(S):
    N = len(S)
    sig = sorted(set(map(int,S[0])))
    sr = {s:int(np.flatnonzero(S[0]==s)[0]) for s in sig}
    rows = [[packed(z) for z in ((m>>S)&1)] for m in range(64)]
    def build(m):
        adj = [0]*(4+4*N)
        reps = []
        for i in banks:
            a = 4+N*i
            adj[i] = (15^(1<<i)) | (((1<<N)-1)<<a)
            l = m[key(i,i)]
            adj[a:a+N] = [(1<<i)|(z<<a) for z in rows[l]]
            reps.append((i,a))
            reps.extend((a,a+sr[s]) for s in sig if l>>s&1)
        for i,j in cross:
            a,b = 4+N*i,4+N*j
            z = m[key(i,j)]
            reps.append((i,j))
            for k,line in enumerate(rows[z]):
                adj[a+k] |= line<<b
                adj[b+k] |= line<<a
            reps.extend((a,b+sr[s]) for s in sig if z>>s&1)
        return adj,reps
    return build

def verify_path(adj,w):
    assert len(set(w))==6
    assert all(((adj[w[i]]>>w[j])&1)==(j==i+1) for i,j in combinations(range(6),2))

def path6(adj,reps):
    for c,d in reps:
        out = ~(adj[c]|adj[d])
        L = [(b,adj[b]&out) for b in bits(adj[c]&~(adj[d]|(1<<d))) if adj[b]&out]
        R = [(e,adj[e]&out) for e in bits(adj[d]&~(adj[c]|(1<<c))) if adj[e]&out]
        for b,A in L:
            for e,F in R:
                if adj[b]>>e&1: continue
                ff = F&~adj[b]
                if not ff: continue
                for a in bits(A&~adj[e]):
                    fs = ff&~adj[a]
                    if fs:
                        w = (a,b,c,d,e,next(bits(fs)))
                        verify_path(adj,w)
                        return w
    return None

def exact_game40(adj):
    n = len(adj)
    assert n==40
    cl = np.array([a|1<<i for i,a in enumerate(adj)],dtype=np.uint64)
    moves = [list(bits(int(z))) for z in cl]
    one = cl[:,None,None]|cl[None,:,None]|cl[None,None,:]
    W = one.copy()
    allv = np.uint64((1<<n)-1)
    h = 1
    while True:
        good = np.flatnonzero(W==allv)
        if good.size:
            return h,tuple(map(int,np.unravel_index(good[0],W.shape)))
        pre = np.zeros_like(W)
        for r,z in enumerate(cl):
            pre |= np.where((W&z)==z,np.uint64(1<<r),np.uint64(0))
        for axis in range(3):
            old = np.moveaxis(pre,axis,0)
            out = np.empty_like(old)
            for i,ns in enumerate(moves):
                out[i] = np.bitwise_or.reduce(old[ns],axis=0)
            pre = np.moveaxis(out,0,axis)
        new = pre|one
        assert np.all((new&W)==W)
        if np.array_equal(new,W):
            R = W^allv
            return None,(h,min(int(z).bit_count() for z in R.flat),
                         sum(int(z).bit_count() for z in R.flat),
                         hashlib.sha256(R.astype('<u8').tobytes()).hexdigest())
        h += 1
        W = new

def run(d):
    S = np.vectorize(enc.__getitem__,otypes=[np.uint8])(raw(d))
    N = len(S)
    sig = sorted(set(map(int,S[0])))
    inner = [s for s in sig if s!=5]
    T = scalar if d==1 else stable
    tri = {s:[(enc[b],enc[c]) for a,b,c in T if enc[a]==s] for s in sig}
    build = graph_factory(S)
    if d==2:
        # Positive control: exact escape invariant for the original independent-bank seed.
        seed = tuple(0 if i==j else 32|(1<<(1+(i+j)%4)) for i,j in pairs)
        adj,_ = build(seed)
        w = (4,96,1,2,187,284)
        verify_path(adj,w)
        cl = [a|(1<<i) for i,a in enumerate(adj)]
        sats = ((1<<len(adj))-1)^15
        initial_lb = sats.bit_count()-3*max((z&sats).bit_count() for z in cl)
        minima = []
        for i in banks:
            r = 4+N*i
            replies = cl[r]&sats
            covers = sorted({z&replies for j,z in enumerate(cl) if j!=r})
            best = [0,0]
            for a,b,c in combinations_with_replacement(covers,3):
                z = a|b|c
                t = (z>>r)&1
                best[t] = max(best[t],z.bit_count())
            minima.append(tuple(replies.bit_count()-x for x in best))
        print("seed n, edges, initial safe satellite lower bound, min safe replies "
              "(r unthreatened, threatened) by bank, induced P6:",
              len(adj),sum(a.bit_count() for a in adj)//2,initial_lb,minima,w,flush=True)
        assert initial_lb>0 and min(min(p) for p in minima)>0

    # Start with ONLY impossibility of loops, unattainable signatures, empty
    # cross pairs (three hubs suffice), and actual four-distinct-bank hub P6s.
    # In particular this time no complete-pair or clique shortcut is assumed.
    sv = Solver(name='g4')
    clauses = set()
    def add(c):
        c = tuple(sorted(c))
        if c not in clauses:
            clauses.add(c)
            sv.add_clause(list(c))
    def exclude(c):
        for f in actions:
            add(f[v] if v>0 else -f[-v] for v in c)
    for i,j in pairs:
        for s in range(6):
            if s not in sig or (i==j and s==5): add([-var(i,j,s)])
        if i!=j: add([var(i,j,s) for s in sig])
    U = np.empty((N,N,N,6),dtype=np.int32)
    U[...,0]=S[0,:,None,None]; U[...,1]=S[0,None,:,None]; U[...,2]=S[0,None,None,:]
    U[...,3]=S[:,:,None]; U[...,4]=S[:,None,:]; U[...,5]=S[None,:,:]
    signatures4 = np.unique((U*(8**np.arange(6,dtype=np.int32))).sum(-1))
    for code in signatures4:
        vs = [var(i,j,int((code>>(3*k))&7)) for k,(i,j) in enumerate(cross)]
        for a,b in [(0,5),(1,4),(2,3)]:
            add([-v if k in (a,b) else v for k,v in enumerate(vs)])

    @lru_cache(None)
    def cover(t,m):
        return all(((m>>b)|(m>>c))&1 for b,c in tri[t])
    @lru_cache(None)
    def local(t,l,m,h):
        return all((not((l|32)>>b&1) or (m>>c&1)) and
                   (not(m>>b&1) or ((h|32)>>c&1)) for b,c in tri[t])
    @lru_cache(None)
    def lock(t,l,m,h):
        # Adjacent endpoints x in i, y in j jointly dominate BOTH endpoint
        # banks. Any edge between safe vertices in the other two banks
        # would give a hub P6; hence the third cop can switch hubs safely.
        return (m>>t&1) and all((((l|32)>>b | m>>c)&1) and
                                 ((m>>b | (h|32)>>c)&1) for b,c in tri[t])
    def exact(i,j,m):
        return [(-1 if m>>s&1 else 1)*var(i,j,s) for s in (sig if i!=j else inner)]
    def obstruction(M):
        for i in banks:
            others = [j for j in banks if j!=i]
            for t in sig:
                if all(cover(t,M[key(i,j)]) for j in others):
                    c = []
                    for j in others:
                        m = M[key(i,j)]
                        for s in sig:
                            if m>>s&1 and cover(t,m^(1<<s)): m ^= 1<<s
                        c.extend(-var(i,j,s) for s in bits(m))
                    return "dominating triple",c
            for j in others:
                l,m,h = M[key(i,i)],M[key(i,j)],M[key(j,j)]
                for t in sig:
                    if local(t,l,m,h):
                        for s in inner:
                            if not(l>>s&1) and local(t,l|1<<s,m,h): l |= 1<<s
                            if h>>s&1 and local(t,l,m,h^(1<<s)): h ^= 1<<s
                        return "local hub win",exact(i,j,m)+[var(i,i,s) for s in inner if not(l>>s&1)]+[-var(j,j,s) for s in bits(h)]
                    if lock(t,l,m,h):
                        for s in inner:
                            if l>>s&1 and lock(t,l^(1<<s),m,h): l ^= 1<<s
                            if h>>s&1 and lock(t,l,m,h^(1<<s)): h ^= 1<<s
                        for s in sig:
                            if m>>s&1 and lock(t,l,m^(1<<s),h): m ^= 1<<s
                        return "two guarded banks",[-var(a,b,s) for a,b,z in
                                                   [(i,i,l),(i,j,m),(j,j,h)] for s in bits(z)]
        adj,reps = build(M)
        w = path6(adj,reps)
        if w is not None:
            c = set()
            for i,j in combinations(range(6),2):
                if min(w[i],w[j])<4: continue
                a,x = divmod(w[i]-4,N); b,y = divmod(w[j]-4,N)
                v = var(a,b,int(S[x,y]))
                c.add(-v if j==i+1 else v)
            assert not any(-v in c for v in c)
            return "explicit P6",c
        if d==1:
            h,cert = exact_game40(adj)
            if h is None:
                print("COUNTEREXAMPLE d=1, masks, fixed-point certificate",M,cert,flush=True)
                return "counterexample",None
            return "exact cop game horizon "+str(h),sum((exact(i,j,z) for (i,j),z in zip(pairs,M)),[])
        print("unresolved d>=2 mask assignment",M,flush=True)
        return "unresolved",None

    count = Counter()
    while sv.solve():
        model = set(sv.get_model())
        M = tuple(sum(1<<s for s in sig if var(i,j,s) in model) for i,j in pairs)
        why,c = obstruction(M)
        if c is None: return
        assert all(v not in model for v in c)
        count[why] += 1
        exclude(c)
    with Solver(name='m22',bootstrap_with=sorted(clauses)) as audit:
        assert not audit.solve()
    print("UNSAT independently replayed:", "d=1" if d==1 else "all d>=2",
          "triangle types",len(T),"hub types",len(signatures4),
          "distinct clauses",len(clauses),"certificate counts",dict(count),flush=True)

run(1)
run(2)
```
