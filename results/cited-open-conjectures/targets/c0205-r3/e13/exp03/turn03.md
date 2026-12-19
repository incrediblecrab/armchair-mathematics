```python
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache
from threading import Timer
from time import monotonic
import numpy as np
from pysat.solvers import Solver

# Measure both objectives: simultaneous converse orbits and actual critical arcs.
# Enumerate cuts by first deleting the three vertices, independently of any
# half-cut feasibility or degree-closure routine from the previous runs.
start = monotonic()
I = range(9)
F = 511
V = (1 << 18) - 1
H = [(i,j) for i in I for j in I if i//3 == j//3 and (not i%3 or not j%3)]
bits = [tuple(i for i in I if x>>i&1) for x in range(512)]
pop = np.array([len(t) for t in bits])
sub = [np.array([t for t in range(512) if not t&~x],dtype=np.int16) for x in range(512)]
deletions = [sum(1<<i for i in z) for k in range(4) for z in combinations(range(18),k)]
assert len(deletions)==988 and sum(s.bit_count()==3 for s in deletions)==816

def match(v):
    if not v:
        yield ()
    for i in range(1,len(v)):
        for t in match(v[1:i]+v[i+1:]):
            yield ((v[0],v[i]),)+t

pool = {m for z in combinations(I,6) for m in match(z)}
G = [tuple(3*t[i//3]+(3-i%3 if i%3 and s[i//3] else i%3) for i in I)
     for t in permutations(range(3)) for s in product(range(2),repeat=3)]
reps = []
while pool:
    m = min(pool)
    orb = {tuple(sorted(tuple(sorted((g[i],g[j]))) for i,j in m)) for g in G}
    reps.append((m,len(orb)))
    pool -= orb
assert len(reps)==54 and sum(w for _,w in reps)==1260

@lru_cache(None)
def rect(p,q):
    return sum(q<<(9*i) for i in bits[p])

def lits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()
        mask ^= b

slots = [rect(1<<i,F^(1<<i)) for i in I]+[rect(F^(1<<j),1<<j) for j in I]
cross = np.zeros((512,512),dtype=np.int8)
label = np.full((512,512),-1,dtype=np.int8)
masks = np.arange(512)
for i,j in H:
    z = ((masks[:,None]>>j) & (masks[None,:]>>i) & 1).astype(bool)
    cross[z] += 1
    if not i%3:
        label[z] = j
label[cross!=1] = -1

blocks = []
for s in deletions:
    if s.bit_count()!=3:
        continue
    sa,sb = s&F,s>>9
    a,b = sub[F^sa],sub[F^sb]  # W_A and U_B
    p,r = (F^sa)^a,(F^sb)^b  # U_A and W_B
    # In either matrix rectangle P x Q, a row needs >=3 of 8 cells
    # and a leaf column needs 4 of 8. Do not impose witness symmetry.
    def capacity(p,q):
        return ((p==0)|(pop[q]<=5)) & ((q==0)|(pop[p]<=np.where(q&438,4,6)))
    x,y = np.flatnonzero(capacity(p,a)),np.flatnonzero(capacity(r,b))
    u,v = np.nonzero(label[a[x,None],b[y][None,:]]>=0)
    x,y = x[u],y[v]
    blocks.append((p[x],a[x],r[y],b[y],label[a[x],b[y]]))
P,A,R,B,E = map(np.concatenate,zip(*blocks))
del blocks
print("fixed-heavy-single-crossing ordered cuts after elementary capacities",len(E),flush=True)

def build(m):
    mate = dict(m)
    mate.update({j:i for i,j in m})
    im = np.array([sum(1<<mate[i] for i in bits[t] if i in mate) for t in range(512)])
    need = [4-int(i in mate) for i in I]+[2 if not j%3 else 4 for j in I]
    cn = []
    for z,k in zip(slots,need):
        vs = list(lits(z))
        cn.extend([list(t) for t in combinations(vs,len(vs)-k+1)])
        cn.extend([[-h for h in t] for t in combinations(vs,k+1)])
    pure = set()
    for x in range(1,512):
        ext_in = {i for i,j in H if x>>j&1}
        for rev,h in ((False,len(bits[int(im[x])])),(True,len(ext_in))):
            if h>=4:
                continue
            outside = bits[F^x]
            for t in combinations(outside,min(3-h,len(outside))):
                y = (F^x)^sum(1<<i for i in t)
                pure.add(rect(y,x) if rev else rect(x,y))
    cn.extend(list(lits(z)) for z in pure)
    keep = (im[P]&R)==0
    p,a,r,b,e = (arr[keep].tolist() for arr in (P,A,R,B,E))
    opts = [set() for _ in I]
    for pp,aa,rr,bb,j in zip(p,a,r,b,e):
        opts[j].add(rect(pp,aa)|rect(rr,bb))
    top = 90
    ids = {}
    for j in I:
        minimal = []
        for z in sorted(opts[j],key=lambda t:(t.bit_count(),t)):
            if any((z&x).bit_count()>8-k for x,k in zip(slots,need)):
                continue
            if not any((t&z)==t for t in minimal):
                minimal.append(z)
        choice = []
        for z in minimal:
            if z not in ids:
                top += 1
                ids[z] = top
                cn.extend([-top,-v] for v in lits(z))
            choice.append(ids[z])
        cn.append([-(82+j),*choice])
    return cn,top

def reach(seed,rows,live):
    seen = front = seed
    while front:
        nxt = 0
        while front:
            b = front & -front
            nxt |= rows[b.bit_length()-1]
            front ^= b
        front = nxt & live & ~seen
        seen |= front
    return seen

def inspect(m,mat):
    row = mat[:]+[sum(1<<(9+j) for j in I if mat[j]>>i&1) for i in I]
    for i,j in m:
        row[i] |= 1<<(9+j)
        row[j] |= 1<<(9+i)
    for i,j in H:
        row[9+i] |= 1<<j
    inc = [sum(1<<i for i in range(18) if row[i]>>j&1) for j in range(18)]
    assert [(a.bit_count(),b.bit_count()) for a,b in zip(row,inc)]==[(4,5)]*9+[(5,4)]*9
    cuts = set()
    for s in deletions:
        live = V^s
        root = live & -live
        for rev,adj in ((False,row),(True,inc)):
            z = reach(root,adj,live)
            if z!=live:
                u,w = (live^z,z) if rev else (z,live^z)
                cuts.add(rect(u&F,w&F)|rect(w>>9,u>>9))
    if cuts:
        return cuts,{}
    cert = {}
    for i,j in H:
        v = 9+i
        row[v] ^= 1<<j
        for s in deletions:
            if s & ((1<<v)|(1<<j)):
                continue
            u = reach(1<<v,row,V^s)
            if not (u>>j&1):
                assert s.bit_count()==3
                cert[i,j] = u,s
                break
        row[v] |= 1<<j
        if (i,j) in cert:
            u,s = cert[i,j]
            w = V^(u|s)
            assert [(h,t) for h in range(18) if u>>h&1 for t in range(18)
                    if row[h]&w&(1<<t)]==[(v,j)]
    assert all(((i,j) in cert)==((j,i) in cert) for i,j in H)
    return set(),cert

weights = ((1,)*9,tuple(1 if not j%3 else 2 for j in I))
wt = [[sum(w[j] for j in bits[x]) for x in range(512)] for w in weights]
best = (0,0)
def record(idx,mat,cert):
    global best
    n = sum(i%3==0 for i,j in cert)
    if (len(cert),n)>best:
        best = len(cert),n
        print("ATTAINMENT actual arcs,orbits",best,"matching",reps[idx][0],
              "A masks",mat,"critical heavy (i,j):(U,S)",cert,flush=True)
    return (n,len(cert))

lo = [[0,0] for _ in reps]
hi = [[4,8] for _ in reps]  # prior certified global orbit ceiling
again = Counter()
extras = Counter()
for idx,(m,weight) in enumerate(reps):
    if monotonic()-start>267:
        break
    cn,top = build(m)
    with Solver(name='g4',bootstrap_with=cn) as sol:
        def ask(obj,k,seconds):
            global top
            top += 1
            gate = top
            for x in range(512):
                if wt[obj][x]<k and all(wt[obj][x|(1<<j)]>=k for j in bits[F^x]):
                    sol.add_clause([-gate,*[82+j for j in bits[F^x]]])
            end = min(start+278,monotonic()+seconds)
            try:
                while monotonic()<end:
                    timer = Timer(max(.001,end-monotonic()),sol.interrupt)
                    timer.start()
                    try:
                        ans = sol.solve_limited(assumptions=[gate],expect_interrupt=True)
                    finally:
                        timer.cancel()
                        timer.join()
                        sol.clear_interrupt()
                    if ans is not True:
                        return 'U' if ans is False else '?'
                    on = set(sol.get_model())
                    mat = [sum(1<<j for j in I if j!=i and 1+9*i+j in on) for i in I]
                    cuts,cert = inspect(m,mat)
                    if cuts:
                        for z in cuts:
                            sol.add_clause(list(lits(z)))
                        extras[idx] += len(cuts)
                        continue
                    v = record(idx,mat,cert)
                    assert v[obj]>=k and all(a<=b for a,b in zip(v,hi[idx]))
                    for t in range(2):
                        lo[idx][t] = max(lo[idx][t],v[t])
                    return 'S'
                return '?'
            finally:
                sol.add_clause([-gate])
        result = ask(0,5,1.2)
        again[result] += 1
        if result=='U':
            for t in combinations(range(82,91),5):
                sol.add_clause([-x for x in t])
        for obj in (1,0):
            for k in range(hi[idx][obj],0,-1):
                if k<=lo[idx][obj] or monotonic()-start>275:
                    break
                res = ask(obj,k,1.8)
                if res=='U':
                    hi[idx][obj] = min(hi[idx][obj],k-1)
                elif res=='S':
                    break
        assert all(a<=b for a,b in zip(lo[idx],hi[idx]))
        print("rep",idx,"weight",weight,"five-orbit crosscheck",result,
              "(orbits,arcs) lower",lo[idx],"upper",hi[idx],
              "elapsed",round(monotonic()-start,1),flush=True)
print("independent five-orbit queries",dict(again),"separated clauses",sum(extras.values()))
print("global actual arcs,orbits attained",best,"upper",tuple(max(h[i] for h in hi) for i in (1,0)))
for t,name in enumerate(("orbits","arcs")):
    hr,hw = Counter(),Counter()
    for l,h,(_,w) in zip(lo,hi,reps):
        hr[l[t],h[t]] += 1
        hw[l[t],h[t]] += w
    print(name,"(lower,upper) histogram of representatives",dict(hr),"of placements",dict(hw))
```
