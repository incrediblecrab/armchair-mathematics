```python
from collections import deque
from fractions import Fraction
from itertools import combinations
import numpy as np
from pysat.solvers import Solver
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components

# PSU4(3) = P Omega^-_6(3), just above the previous order cutoff.
# A hemisystem is a subset of Q^-(5,3) meeting each generator line twice.
pw = 3**np.arange(6)
raw = np.arange(729)[:,None] // pw % 3
can = np.minimum(np.arange(729), (-raw % 3) @ pw)
points = np.flatnonzero((can == np.arange(729)) & (can != 0))
v = raw[points]
def proj(z):
    k = can[(z % 3) @ pw]
    assert np.all(k != 0)
    return np.searchsorted(points,k)
def pm(m):
    return proj(v @ m.T).astype(np.uint16)
I = np.eye(6,dtype=int)
def reflection(u):
    return (I - (2*pow(int(u@u)%3,-1,3))*np.outer(u,u)) % 3
def cyc(c):
    p = list(range(6))
    for j,k in zip(c,c[1:]+c[:1]):
        p[j] = k
    return I[:,p]
r = reflection(I[0])
gens = [cyc([0,1,2]),cyc([1,2,3,4,5]),r@reflection(I[1])%3,
        reflection(I[:4].sum(axis=0))@r%3]
assert all(np.array_equal(g.T@g%3,I) for g in gens)
pg = [pm(g) for g in gens]
def setorbit(seed, steps):
    seed = tuple(sorted(map(int,seed)))
    items, ids = [seed],{seed:0}
    moves = [[] for _ in steps]
    for b in items:
        for i,s in enumerate(steps):
            z = tuple(sorted(int(j) for j in s[list(b)]))
            if z not in ids:
                ids[z] = len(items)
                items.append(z)
            moves[i].append(ids[z])
    return np.array(items,dtype=np.uint16),np.array(moves,dtype=np.uint16)

frame,fg = setorbit(proj(I),pg)
n = len(frame)
assert n == 567
gg = [np.r_[f,s+n].astype(np.uint16) for f,s in zip(fg,pg)]
e = np.arange(n+len(v),dtype=np.uint16)
T = np.empty((n,len(e)),dtype=np.uint16)
T[0] = e
seen, todo = {0},[0]
for f in todo:
    for g in gg:
        j = int(g[f])
        if j not in seen:
            seen.add(j)
            todo.append(j)
            T[j] = g[T[f]]
rows = np.arange(n)[:,None]
Ti = np.empty_like(T)
Ti[rows,T] = e

Hlist,keys = [e],{e.tobytes()}
for h in Hlist:
    for s in gg[:3]:
        a = s[h]
        k = a.tobytes()
        if k not in keys:
            keys.add(k)
            Hlist.append(a)
assert len(Hlist)==5760
for f in range(n):
    for s in gg:
        assert Ti[s[f]][s[T[f]]].tobytes() in keys
hp = np.array(Hlist)
del Hlist,keys
H,G = len(hp),n*len(hp)
assert G == 3265920
B,stab = [],np.arange(H)
while len(stab)>1:
    b = int(np.argmin(np.count_nonzero(hp[stab]==e,axis=0)))
    B.append(b)
    stab = stab[hp[stab,b]==b]
assert len(B)<=6
B = np.array(B)
def code(a):
    w = np.zeros(a.shape[:-1],dtype=np.uint64)
    for i in range(len(B)):
        w = (w<<10) | a[...,i].astype(np.uint64)
    return w
hk = code(hp[:,B])
sort = np.argsort(hk)
hk,hp = hk[sort],hp[sort]
assert np.all(hk[1:]>hk[:-1])
def hid(a):
    w = code(a)
    ix = np.searchsorted(hk,w)
    assert np.all(ix<H) and np.array_equal(hk[ix],w)
    return ix
hpi = np.empty_like(hp)
hpi[np.arange(H)[:,None],hp] = e
ih = hid(hpi[:,B])
del hpi
ide = int(hid(e[B]))

anchors,tables,masses,reps = [],[],[],[]
owner = np.full(n,-1,dtype=int)
tr = np.zeros(n,dtype=int)
off = 0
for f in range(n):
    if owner[f]>=0:
        continue
    orbit,first = np.unique(hp[:,f],return_index=True)
    owner[orbit] = len(anchors)
    tr[orbit] = first
    anchors.append(f)
    K = np.flatnonzero(hp[:,f]==f)
    assert len(orbit)*len(K)==H
    kg,left,closed = [],[],{ide}
    for k in K:
        if int(k) in closed:
            continue
        kg.append(k)
        left.append(hid(hp[k][hp[:,B]]))
        q0 = deque(closed)
        while q0:
            z = q0.popleft()
            for step in left:
                w = int(step[z])
                if w not in closed:
                    closed.add(w)
                    q0.append(w)
    assert len(closed)==len(K)
    moves = []
    for k in kg:
        khat = Ti[f][hp[k][T[f]]]
        moves.append(hid(khat[hp[:,hp[ih[k],B]]]))
    if moves:
        a = np.tile(np.arange(H),len(moves))
        b = np.concatenate(moves)
        graph = coo_matrix((np.ones(len(a),dtype=bool),(a,b)),shape=(H,H)).tocsr()
        cnt,lbl = connected_components(graph,directed=False)
    else:
        cnt,lbl = H,np.arange(H)
    _,first = np.unique(lbl,return_index=True)
    tables.append(off+lbl)
    masses.extend((len(orbit)*np.bincount(lbl)).tolist())
    reps.extend((f,int(h)) for h in first)
    off += cnt
mass = np.array(masses)
tables = np.array(tables)
af = np.array(anchors)[owner]
assert int(mass.sum())==G
def hclasses(act):
    f = act(np.zeros((1,1),dtype=np.uint16))[:,0]
    h = tr[f]
    y = hp[ih[h,None],act(hp[h[:,None],B])]
    return tables[owner[f],hid(Ti[af[f,None],y])]
gc = np.full(len(mass),-1,dtype=int)
R,products = [],[]
for i,(f,h) in enumerate(reps):
    if gc[i]>=0:
        continue
    x = T[f][hp[h]]
    def conj(w):
        return Ti[rows,x[T[rows,w]]]
    ids,mult = np.unique(hclasses(conj),return_counts=True)
    assert i in ids and np.all(gc[ids]==-1)
    gc[ids] = len(R)
    size = int(mass[ids].sum())
    assert H%int(mass[i])==0
    c = H//int(mass[i])*int(mult[ids==i][0])
    assert size*c==G
    order,z = 1,x
    while not np.array_equal(z,e):
        z = x[z]
        order += 1
        assert order<=50
    p = x[n:]-n
    # Ternary column encoding of a projective representative, up to common sign.
    V = v[p[proj(I)]].copy()
    for j in range(1,6):
        if proj(V[0]+V[j]) != p[proj(I[0]+I[j])]:
            V[j] = -V[j]
    assert np.array_equal(pm(V.T),p)
    R.append((p,order,c,size,tuple((V%3@pw).tolist())))
    products.append(np.unique(hclasses(lambda w:x[conj(w)])))
assert np.all(gc>=0) and sum(G//r[2] for r in R)==G
edges = [set(map(int,gc[a])) for a in products]
for j,r0 in enumerate(R):
    if r0[1]==1:
        continue
    seen,todo = {j},[j]
    for k in todo:
        for w in edges[k]-seen:
            seen.add(w)
            todo.append(w)
    assert sum(R[k][3] for k in seen)>G//2
print("PSU4(3) order and class-size sum",G,sum(r[3] for r in R),
      "simplicity verified; (local ID, order, centralizer, ternary columns):",flush=True)
for j,r0 in enumerate(R,1):
    print(j,r0[1],r0[2],r0[4])

norm = np.sum(v*v,axis=1)%3
sing = np.flatnonzero(norm==0)
assert len(sing)==112
lineparts = []
for i in range(len(v)-1):
    js = np.arange(i+1,len(v))
    lineparts.append(np.sort(np.column_stack((np.full(len(js),i),js,
                         proj(v[i]+v[js]),proj(v[i]-v[js]))),axis=1))
lines = np.unique(np.concatenate(lineparts),axis=0)
assert len(lines)==11011
tot = lines[np.all(norm[lines]==0,axis=1)]
assert len(tot)==280
sim = np.kron(np.eye(3,dtype=int),np.array([[1,1],[1,-1]]))%3
simperm = pm(sim)

actions = []
def add(label,seed):
    F,m = setorbit(seed,pg)
    actions.append((label,F,m))
for k in range(3):
    add("point_norm"+str(k),[np.flatnonzero(norm==k)[0]])
add("frame_norm1",proj(I))
add("frame_norm2",simperm[proj(I)])
remain = {tuple(map(int,L)) for L in lines}
while remain:
    f = min(remain)
    F,m = setorbit(f,pg)
    remain.difference_update(map(tuple,F.tolist()))
    ns = int(np.count_nonzero(norm[list(f)]==0))
    if len(F)<4096 and ns!=1:
        actions.append(("line_with_%d_singular_points"%ns,F,m))

# Construct Segre hemisystems by their incidence definition, not an assumed fusion.
clauses = []
for line in tot:
    ids = np.searchsorted(sing,line)+1
    for t in combinations(map(int,ids),3):
        clauses.extend([list(t),[-a for a in t]])
with Solver(name="g3",bootstrap_with=clauses) as sat:
    assert sat.solve()
    seed = tuple(int(sing[i-1]) for i in sat.get_model() if i>0)
assert len(seed)==56 and np.all(np.isin(tot,seed).sum(axis=1)==2)
allhemi,_ = setorbit(seed,pg+[pm(r),pm(reflection(I[0]+I[1])),simperm])
unused = set(map(tuple,allhemi.tolist()))
hc = 0
while unused:
    t = min(unused)
    F,m = setorbit(t,pg)
    assert set(map(tuple,F.tolist())) <= unused
    unused.difference_update(map(tuple,F.tolist()))
    hc += 1
    actions.append(("hemisystem_"+str(hc),F,m))
print("Hemisystem extended-group orbit",len(allhemi),"split into",hc,
      "PSU4(3) orbits",flush=True)

# A transitive group is primitive iff each non-diagonal orbital graph is connected.
# A subgroup of the point stabilizer suffices for selecting test pairs: it can
# only give *more* pairs to check. Congruence closure gives graph components.
def prim(m):
    d = m.shape[1]
    eye = np.arange(d,dtype=np.uint16)
    u = np.empty((d,d),dtype=np.uint16)
    u[0] = eye
    got = np.zeros(d,dtype=bool)
    got[0] = True
    todo = [0]
    for i in todo:
        for s in m:
            j = int(s[i])
            if not got[j]:
                got[j] = True
                u[j] = s[u[i]]
                todo.append(j)
    assert np.all(got)
    rng = np.random.default_rng(224)
    hh = []
    for _ in range(16):
        i = rng.integers(d)
        s = m[rng.integers(len(m))]
        ui = np.empty(d,dtype=np.uint16)
        ui[u[s[i]]] = eye
        hh.append(ui[s[u[i]]])
    assert all(h[0]==0 for h in hh)
    a = np.tile(eye,len(hh))
    b = np.concatenate(hh)
    graph = coo_matrix((np.ones(len(a),dtype=bool),(a,b)),shape=(d,d)).tocsr()
    _,lbl = connected_components(graph,directed=False)
    _,first = np.unique(lbl,return_index=True)
    steps = m.tolist()
    for j in first:
        if j==0:
            continue
        par = list(range(d))
        def root(i):
            while par[i]!=i:
                par[i] = par[par[i]]
                i = par[i]
            return i
        queue = [(0,int(j))]
        comps = d
        for a,b in queue:
            aa,bb = root(a),root(b)
            if aa!=bb:
                par[bb] = aa
                comps -= 1
                if comps==1:
                    break
                queue.extend((s[a],s[b]) for s in steps)
        if comps>1:
            return False,d//comps
    return True,d

for label,F,m in actions:
    assert len(F)<4096
    fixes = [int(np.count_nonzero(np.all(np.sort(p[F],axis=1)==F,axis=1)))
             for p,_,_,_,_ in R]
    assert sum(r[3]*f for r,f in zip(R,fixes))==G
    zz = [(j,r[2]) for j,(r,f) in enumerate(zip(R,fixes),1) if f==0]
    D = sum(G//c for _,c in zz)
    print("RESULT",label,"degree",len(F),"primitive/block-size",prim(m),
          "D",D,"delta",Fraction(D,G),"325D-89|G|",325*D-89*G,
          "zero (ID,C)",zz,flush=True)
```
