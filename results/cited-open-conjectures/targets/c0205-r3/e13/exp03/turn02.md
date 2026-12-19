```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from threading import Timer
from time import monotonic
import numpy as np
from pysat.solvers import Solver

start = monotonic()
I = range(9)
F = 511
V = (1 << 18) - 1
centers = (0, 3, 6)
H = [(i,j) for i in I for j in I if i//3 == j//3 and (i%3 == 0 or j%3 == 0)]
bits = [[i for i in I if x >> i & 1] for x in range(512)]
pop = np.array([len(z) for z in bits], dtype=np.int16)
hn = [sum(1<<i for i in I if any((i,j) in H for j in bits[q])) for q in range(512)]

def match(v):
    if not v:
        yield ()
    else:
        for i in range(1,len(v)):
            for rem in match(v[1:i]+v[i+1:]):
                yield ((v[0],v[i]),)+rem

pool = {m for six in combinations(I,6) for m in match(six)}
G = [tuple(3*t[i//3] + (3-i%3 if i%3 and s[i//3] else i%3) for i in I)
     for t in permutations(range(3)) for s in product(range(2),repeat=3)]
reps = []
while pool:
    m = min(pool)
    orb = {tuple(sorted(tuple(sorted((t[i],t[j]))) for i,j in m)) for t in G}
    reps.append((m,len(orb)))
    pool -= orb
assert (len(reps),sum(w for _,w in reps)) == (54,1260)

@lru_cache(None)
def rect(p,q):
    return sum(1 << (9*i+j) for i in bits[p] for j in bits[q])

def literals(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()
        mask ^= b

slots = [rect(1<<i,F^(1<<i)) for i in I]+[rect(F^(1<<i),1<<i) for i in I]
half = [(p,q,9-len(bits[p])-len(bits[q])) for p in range(512) for q in range(1,512)
        if not (p&q) and 6 <= len(bits[p])+len(bits[q]) <= 9]
P,Q,S = np.array(half,dtype=np.int16).T
Z = [rect(p,q) for p,q,_ in half]
M = np.arange(512)
cross = np.zeros((512,512),dtype=np.int8)
label = np.full((512,512),-1,dtype=np.int8)
for i,j in H:
    z = ((M[:,None]>>j) & (M[None,:]>>i) & 1).astype(bool)
    cross[z] += 1
    if i%3 == 0:
        label[z] = j
label[cross!=1] = -1
# Only pure-set expansion that is independent of the internal entries.
base = S + np.array([len(bits[hn[int(q)]]) for q in Q]) >= 4
edges = []
for k in range(4):
    a0 = np.where(base & (S==k))[0]
    b = np.where(base & (S==3-k))[0]
    for a in np.array_split(a0, (len(a0)+95)//96):
        i,j = np.nonzero(label[Q[a,None],Q[b][None,:]]>=0)
        x,y = a[i],b[j]
        e = label[Q[x],Q[y]]
        ok = (e%3!=0) | (x<=y)
        edges.append((x[ok].astype(np.int16), y[ok].astype(np.int16), e[ok]))
X,Y,E = map(np.concatenate,zip(*edges))
del edges

def degree_closure(forbidden, demands):
    zero,one = forbidden,0
    while True:
        old = zero,one
        for part,k in zip(slots,demands):
            free = part & ~(zero|one)
            need = k-(part&one).bit_count()
            n = free.bit_count()
            if need<0 or need>n:
                return None
            if need==0:
                zero |= free
            elif need==n:
                one |= free
        if old==(zero,one):
            return old

def build(m):
    mate = dict(m)
    mate.update({j:i for i,j in m})
    paired = sum(1<<i for i in mate)
    im = np.array([sum(1<<mate[i] for i in bits[p] if i in mate)
                   for p in range(512)],dtype=np.int16)
    ok = ((P==0) | (S + pop[P & paired] >= 4))
    # Cheap capacity tests; all other propagation uses the actual 72 cells.
    ok &= ((P==0) | (pop[Q]<=np.where((P & (F^paired))!=0,4,5)))
    ok &= pop[P] <= np.where((Q & 438)!=0,4,6)  # 438 = six leaves
    keep = ok[X] & ok[Y] & ((im[P[X]] & P[Y])==0)
    x,y,e = X[keep],Y[keep],E[keep]
    demand = [4-int(i in mate) for i in I]+[2 if i%3==0 else 4 for i in I]
    cn = []
    for part,k in zip(slots,demand):
        xs = list(literals(part))
        cn.extend([list(t) for t in combinations(xs,len(xs)-k+1)])
        cn.extend([[-v for v in t] for t in combinations(xs,k+1)])
    pure = set()
    for p in range(1,512):
        for rev,ext in ((False,int(im[p])),(True,hn[p])):
            k = 3-ext.bit_count()
            if k<0:
                continue
            for t in combinations(bits[F^p],min(k,len(bits[F^p]))):
                q = (F^p)^sum(1<<i for i in t)
                pure.add(rect(q,p) if rev else rect(p,q))
    cn.extend(list(literals(z)) for z in pure)
    cache = {}
    selectors = {}
    top = 90
    nopt = []
    for j in I:
        use = e==j
        raw = {Z[a]|Z[b] for a,b in zip(x[use].tolist(),y[use].tolist())}
        options = set()
        for z in raw:
            if z not in cache:
                cache[z] = degree_closure(z,demand)
            if cache[z] is not None:
                options.add(cache[z])
        minimal = []
        for z,o in sorted(options,key=lambda t:(t[0].bit_count()+t[1].bit_count(),t)):
            if not any((a&z)==a and (b&o)==b for a,b in minimal):
                minimal.append((z,o))
        nopt.append(len(minimal))
        choices = []
        for z,o in minimal:
            if (z,o) not in selectors:
                top += 1
                selectors[z,o] = top
                cn.extend([[-top,-h] for h in literals(z)])
                cn.extend([[-top,h] for h in literals(o)])
            choices.append(selectors[z,o])
        cn.append([-(82+j),*choices])
        if minimal:
            a,b = minimal[0]
            for z,o in minimal[1:]:
                a &= z
                b &= o
            cn.extend([[-(82+j),-h] for h in literals(a)])
            cn.extend([[-(82+j),h] for h in literals(b)])
    gates = {}
    for k in range(5,10):
        top += 1
        gates[k] = top
        for t in combinations(range(82,91),10-k):
            cn.append([-top,*t])
    return cn,gates,nopt

dels = [sum(1<<i for i in z) for k in range(4) for z in combinations(range(18),k)]
assert len(dels)==988
def reach(seed,rows,live):
    front = seen = seed
    while front:
        ns = 0
        while front:
            b = front & -front
            ns |= rows[b.bit_length()-1]
            front ^= b
        front = ns & live & ~seen
        seen |= front
    return seen

def check(m,A):
    rows = A[:] + [sum(1<<(9+j) for j in I if A[j]>>i & 1) for i in I]
    for i,j in H:
        rows[9+i] |= 1<<j
    for i,j in m:
        rows[i] |= 1<<(9+j)
        rows[j] |= 1<<(9+i)
    inc = [sum(1<<i for i in range(18) if rows[i]>>j&1) for j in range(18)]
    assert [(a.bit_count(),b.bit_count()) for a,b in zip(rows,inc)]==[(4,5)]*9+[(5,4)]*9
    cuts = set()
    for s in dels:
        live = V^s
        b = live & -live
        for rev,adj in ((False,rows),(True,inc)):
            r = reach(b,adj,live)
            if r!=live:
                u,w = (live^r,r) if rev else (r,live^r)
                cuts.add(rect(u&F,w&F)|rect(w>>9,u>>9))
    if cuts:
        return cuts,{}
    cert = {}
    for i,j in H:
        v = 9+i
        rows[v] ^= 1<<j
        for s in dels:
            if s & ((1<<v)|(1<<j)):
                continue
            u = reach(1<<v,rows,V^s)
            if not (u>>j&1):
                assert s.bit_count()==3
                cert[i,j] = u,s
                break
        rows[v] |= 1<<j
        if (i,j) in cert:
            u,s = cert[i,j]
            w = V^(u|s)
            assert [(a,b) for a in range(18) if u>>a&1
                    for b in range(18) if rows[a]&w&(1<<b)]==[(v,j)]
    assert all(((i,j) in cert)==((j,i) in cert) for i,j in H)
    return set(),cert

record = (0,0)
def update(idx,A,cert):
    global record
    score = sum(i%3==0 for i,j in cert)
    if (score,len(cert))>record:
        record = score,len(cert)
        print("JOINT RECORD",record,"rep",idx,"m",reps[idx][0],"A",A,"cert",cert,flush=True)
    return score

m0 = ((0,1),(2,3),(4,6))
A0 = [100,392,97,52,386,402,37,282,150]
cuts,cert = check(m0,A0)
assert not cuts and len(cert)==6
update(1,A0,cert)

lo = [0]*54
lo[1] = 4
hi = [9]*54
stats = Counter()
extra = [set() for _ in reps]
def query(idx,sol,gate,k,seconds):
    deadline = monotonic()+seconds
    m = reps[idx][0]
    while monotonic()<deadline:
        timer = Timer(max(.001,deadline-monotonic()),sol.interrupt)
        timer.start()
        try:
            ans = sol.solve_limited(assumptions=[gate],expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            sol.clear_interrupt()
        if ans is False:
            hi[idx] = min(hi[idx],k-1)
            assert hi[idx]>=lo[idx]
            return 'U'
        if ans is None:
            return '?'
        present = {z for z in sol.get_model() if z>0}
        A = [sum(1<<j for j in I if i!=j and 1+9*i+j in present) for i in I]
        cuts,cert = check(m,A)
        if not cuts:
            score = update(idx,A,cert)
            assert k<=score<=hi[idx]
            lo[idx] = max(lo[idx],score)
            return 'S'
        for z in cuts:
            assert z not in extra[idx]
            sol.add_clause(list(literals(z)))
        extra[idx].update(cuts)
    return '?'

for passno in range(4):
    pending = [i for i in range(54) if hi[i]>record[0]]
    if not pending or monotonic()-start>262:
        break
    for pos,idx in enumerate(pending):
        if hi[idx]<=record[0]:
            continue
        if monotonic()-start>265:
            break
        cn,gates,opts = build(reps[idx][0])
        cn.extend(list(literals(z)) for z in extra[idx])
        order = [6,8,7,9,5] if not passno else list(range(record[0]+1,hi[idx]+1))
        logs = []
        with Solver(name='g4' if passno%2==0 else 'm22',bootstrap_with=cn) as sol:
            for k in order:
                if not record[0]<k<=hi[idx]:
                    continue
                remaining = 277-(monotonic()-start)
                if remaining<1:
                    break
                budget = .95 if not passno else min(12,max(1.5,remaining/(len(pending)-pos+1)))
                ans = query(idx,sol,gates[k],k,min(budget,remaining))
                logs.append((k,ans))
                stats[k,ans] += 1
        print("pass",passno,"rep",idx,"degree-closed options",sum(opts),"queries",logs,
              "bounds",(lo[idx],hi[idx]),"elapsed",round(monotonic()-start,1),flush=True)
    print("GLOBAL",record,"upper",max(hi),"upper histogram",dict(Counter(hi)),
          "above verified best",[i for i in range(54) if hi[i]>record[0]],flush=True)
print("final",record,"upper",max(hi),"upper bounds",hi,"stats",dict(stats),
      "separated cuts",sum(map(len,extra)),flush=True)
```
