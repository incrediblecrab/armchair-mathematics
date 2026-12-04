```python
from itertools import permutations, product, combinations
from functools import lru_cache
from collections import defaultdict, Counter
import numpy as np
from pysat.solvers import Solver

# Exact test of all 20 four-row staircases with all 64 face-marking
# choices, including arbitrary mixtures of marked and unmarked panels.
L, R = (0,1,2,3), (4,5,6,7)
vd = (1,2,2,1)
ps = list(permutations(range(4)))
pc = [i.bit_count() for i in range(16)]
pm = [[sum(1<<p[i] for i in range(4) if m>>i&1) for m in range(16)] for p in ps]

@lru_cache(None)
def assignments(n):
    if not n:
        return [()]
    return [t+(x,) for t in assignments(n-1)
            for x in range(min(4,max(t,default=-1)+2))]

@lru_cache(None)
def orient(c):
    images = [tuple(p[x] for x in c) for p in ps]
    z = min(images)
    return z, tuple(i for i,t in enumerate(images) if t==z)

P, idx, bit = [], {}, []
@lru_cache(None)
def intern(c,m,d):
    z,ii = orient(c)
    s = (z,min(tuple(pm[i][t] for t in m) for i in ii),d)
    if s not in idx:
        idx[s] = len(P)
        bit.append(1<<len(P))
        P.append(s)
    return idx[s]

def basehalf(c,m,d,s):
    masks = tuple(15 if pc[m[v]]>=3 else m[v] for v in s)
    # Once saturated the degree is irrelevant to any join.
    ex = tuple(0 if k==15 else min(3-e,d[v]-e) for v,k,e in zip(s,masks,vd))
    return intern(tuple(c[v] for v in s),masks,ex)

@lru_cache(None)
def touch(i,u):
    if not u:
        return i
    c,m,d = P[i]
    return intern(c,tuple(15 if u>>j&1 else x for j,x in enumerate(m)),
                  tuple(0 if u>>j&1 else x for j,x in enumerate(d)))

def adj_of(n,faces,extra):
    adj = [set() for _ in range(n)]
    for a,b in list(extra)+[e for f in faces for e in combinations(f,2)]:
        adj[a].add(b)
        adj[b].add(a)
    return adj

def instances(n,faces,sides,extra=()):
    adj = adj_of(n,faces,extra)
    d = list(map(len,adj))
    inside = set(range(n)).difference(*sides)
    hit = [0]
    for f in faces:
        b = sum(1<<v for v in f)
        hit.extend([u|b for u in hit])
    sh = [[sum(1<<j for j,v in enumerate(s) if u>>v&1) for u in hit] for s in sides]
    panel = len(sides)==2
    ans = [{} if panel else 0 for _ in hit]
    for c in assignments(n):
        m = [sum(1<<x for x in {c[v] for v in row}) for row in adj]
        base = [basehalf(c,m,d,s) for s in sides]
        fail = sum(1<<v for v in inside if pc[m[v]]<min(3,d[v]))
        legal = sum(1<<j for j,(a,b,e) in enumerate(faces)
                    if c[a]!=c[b] and c[a]!=c[e] and c[b]!=c[e])
        w = legal
        while True:
            # At any touched corner the other two corners plus a
            # missing-fourth-color guard already witness three colors.
            if not (fail & ~hit[w]):
                a = touch(base[0],sh[0][w])
                if panel:
                    b = touch(base[1],sh[1][w])
                    rows = ans[w]
                    rows[a] = rows.get(a,0) | bit[b]
                else:
                    ans[w] |= bit[a]
            if not w:
                break
            w = (w-1)&legal
    return ans

@lru_cache(None)
def triang(i,j):
    if j-i<2:
        return [()]
    return [a+b+((i,k,j),) for k in range(i+1,j)
            for a in triang(i,k) for b in triang(k,j)]

caps, spec, panels = {}, {}, {}
def addcaps(k,n,f,s=L,extra=()):
    spec[k] = (n,tuple(f),s,tuple(extra))
    for w,x in enumerate(instances(n,f,(s,),extra)):
        caps[k,w] = x

addcaps("open",4,[],extra=list(zip(L,L[1:])))
addcaps("fan",5,[(i,i+1,4) for i in range(3)])
for n in (4,5,6):
    for j,f in enumerate(triang(0,n-1)):
        addcaps(("polygon",n,j),n,f)
    addcaps(("wheel",n),n+1,[(i,(i+1)%n,n) for i in range(n)])
of = [f for f in product((0,3),(1,4),(2,5)) if not (0 in f and 1 in f)]
cy = (0,2,1,5)
for j in range(4):
    addcaps(("oct-edge",j),6,of,cy[j:]+cy[:j])

def faces(seq):
    i=j=0
    f=[]
    for step in seq:
        f.append((i,4+j,i+1 if step=="L" else 5+j))
        i += step=="L"
        j += step=="R"
    return f

for t in sorted(set(permutations("LLLRRR"))):
    k = "".join(t)
    for w,rows in enumerate(instances(8,faces(k),(L,R))):
        assert rows
        panels[k,w] = rows

def direct(left,word,right,edges_on_failure=False):
    # Independent verification with one variable per (vertex,color).
    edges = set()
    n = 4*(1+len(word))
    def fresh():
        nonlocal n
        n+=1
        return n-1
    def add(a,b):
        assert a!=b
        edges.add(tuple(sorted((a,b))))
    def patch(f,extra,mp,w):
        for a,b in extra:
            add(mp[a],mp[b])
        for j,tri in enumerate(f):
            v = [mp[x] for x in tri]
            for a,b in combinations(v,2):
                add(a,b)
            if w>>j&1:
                g=fresh()
                for a in v:
                    add(a,g)
    for i,(k,w) in enumerate(word):
        patch(faces(k),(),list(range(4*i,4*i+8)),w)
    for (name,w),off in ((left,0),(right,4*len(word))):
        size,f,s,extra = spec[name]
        mp = dict(zip(s,range(off,off+4)))
        for v in range(size):
            if v not in mp:
                mp[v]=fresh()
        patch(f,extra,mp,w)
    adj = [set() for _ in range(n)]
    for a,b in edges:
        adj[a].add(b)
        adj[b].add(a)
    def lit(v,k):
        return 1+4*v+k
    with Solver(name="g3") as sol:
        for v,row in enumerate(adj):
            sol.add_clause([lit(v,k) for k in range(4)])
            for a,b in combinations(range(4),2):
                sol.add_clause([-lit(v,a),-lit(v,b)])
            q=min(3,len(row))
            if q:
                for subset in combinations(range(4),q-1):
                    sol.add_clause([lit(u,k) for u in row for k in range(4) if k not in subset])
        if not sol.solve():
            print("Independent exact CNF: UNSAT; n,m =",n,len(edges),flush=True)
            if edges_on_failure:
                print("edges",sorted(edges),flush=True)
            return False
        model=set(sol.get_model())
        c=[next(k for k in range(4) if lit(v,k) in model) for v in range(n)]
        seen=[len({c[u] for u in row}) for row in adj]
        assert all(t>=min(3,len(row)) for t,row in zip(seen,adj))
        print("Independent coloring",c,"open-neighborhood counts",seen,flush=True)
        return True

print("Previously blocked rainbow/no-credit instance, open ends, unmarked RLLLRR LLLRRR:")
assert direct(("open",0),(("RLLLRR",0),("LLLRRR",0)),("open",0))

def inds(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def apply(rows,x):
    y=0
    for i in inds(x):
        y |= rows[i]
    return y

def minimal(D):
    out={}
    for x in sorted(D,key=int.bit_count):
        if not any((t&x)==t for t in out):
            out[x]=D[x]
    return out

# Work with joined domains: J(F) is the union of possible LEFT panel
# profiles compatible with any member of a reachable right frontier F.
# Inclusion between joined domains suffices for all future panel words.
ops=[]
dom=ran=0
pairs=[]
for k,rows in panels.items():
    a=sum(bit[i] for i in rows)
    b=0
    for v in rows.values():
        b |= v
    dom |= a
    ran |= b
    ops.append((k,a,rows,{}))
    pairs.append(sum(x.bit_count() for x in rows.values()))
print("cap/letter counts, input/output profile counts, min/max relation pairs:",
      len(caps),len(ops),dom.bit_count(),ran.bit_count(),min(pairs),max(pairs),flush=True)

groups=defaultdict(list)
for i,(c,m,d) in enumerate(P):
    groups[c].append(i)
PM=np.array(pm,dtype=np.uint8)
PC=np.array(pc,dtype=np.uint8)
V=np.array(vd,dtype=np.uint8)
joins=[0]*len(P)
for c,g in groups.items():
    m=np.array([P[i][1] for i in g],dtype=np.uint8)
    d=np.array([P[i][2] for i in g],dtype=np.uint8)
    imgs=[PM[j][m] for j in orient(c)[1]]
    hd=V+d
    for i,t,e in zip(g,m,d):
        q=np.minimum(3,hd+e)
        ok=np.zeros(len(g),dtype=bool)
        for k in imgs:
            ok |= np.all(PC[k|t]>=q,axis=1)
        joins[i]=sum(bit[g[int(j)]] for j in np.flatnonzero(ok))

jc={x:apply(joins,x) for x in set(caps.values())}
seeds={jc[x]&dom:(k,()) for k,x in caps.items()}
acc=minimal({jc[x]&ran:k for k,x in caps.items()})
join_in=[x&dom for x in joins]
pool=minimal(seeds)
print("distinct initial joined domains / minimal; minimal right acceptance vectors:",
      len(seeds),len(pool),len(acc),flush=True)

# Compare whole reachable sets across DIFFERENT paths; never discard an
# individual coloring within the frontier for a path being tested.
done=set()
for depth in range(1,13):
    active={s:path for s,path in pool.items() if s not in done}
    if not active:
        print("INDUCTIVE CLOSURE: all nonempty words over 1280 marked staircase letters,"
              " all 421201 ordered cap pairs; final basis",len(pool),flush=True)
        break
    raw={}
    for s,(left,word) in active.items():
        for k,domain,rows,cache in ops:
            z=s&domain
            y=cache.get(z)
            if y is None:
                y=apply(rows,z)
                if len(cache)<192:
                    cache[z]=y
            if y not in raw:
                raw[y]=(left,word+(k,))
    # Every generated frontier contains a minimal generated frontier.
    # Testing those minima against minimal acceptance vectors suffices.
    tiny=minimal(raw)
    worst=10**9
    for y,(left,word) in tiny.items():
        for a,right in acc.items():
            n=(a&y).bit_count()
            if not n:
                print("EXACT DISJOINT",left,word,right,"forward/accept sizes:",
                      y.bit_count(),a.bit_count(),flush=True)
                print("Actual right-cap intersection:",(jc[caps[right]]&y).bit_count())
                assert not direct(left,word,right,True)
                raise SystemExit
            worst=min(worst,n)
    done.update(active)
    D=dict(pool)
    for y,path in tiny.items():
        D.setdefault(apply(join_in,y),path)
    pool=minimal(D)
    print("depth / expanded / distinct raw / minimal raw / min raw size /"
          " min right intersection / new basis / pending:",
          depth,len(active),len(raw),len(tiny),min(x.bit_count() for x in tiny),
          worst,len(pool),sum(s not in done for s in pool),flush=True)
else:
    print("Depth bound reached; no claim beyond checked depths.")
```
