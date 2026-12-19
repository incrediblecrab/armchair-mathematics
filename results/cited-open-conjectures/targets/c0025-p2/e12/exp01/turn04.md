```python
from fractions import Fraction
from itertools import product
from pathlib import Path
from collections import deque
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components

print("Local catalogue files:", [str(p) for pat in ("*primgrp*", "*prim*.grp*", "*prm*.g*")
                                 for p in Path.cwd().glob(pat) if p.is_file()])

# Split octonions over F3: a trace-zero vector (a,u,v) denotes [a,u;v,-a].
pw = 3**np.arange(7)
raw = (np.arange(2187)[:,None] // pw) % 3
neg = (-raw % 3) @ pw
can = np.minimum(np.arange(2187),neg)
point = np.flatnonzero((can == np.arange(2187)) & (can != 0))
vec = raw[point]
pid = np.searchsorted(point,can)
def proj(v):
    c = (np.asarray(v)%3) @ pw
    assert np.all(c != 0)
    return pid[c]
def q(x):
    return (-x[...,0]**2 - (x[...,1:4]*x[...,4:]).sum(axis=-1)) % 3
def cross(x,y):
    a,u,v = x[0],x[1:4],x[4:]
    b,w,z = y[0],y[1:4],y[4:]
    return np.r_[2*(u@z-v@w), a*w-b*u-np.cross(v,z),
                 b*v-a*z+np.cross(u,w)] % 3
E = np.eye(7,dtype=int)
mats = []
for m in (np.roll(np.eye(3,dtype=int),1,axis=0),
          np.eye(3,dtype=int)+np.array([[0,1,0],[0,0,0],[0,0,0]])):
    mi = np.linalg.matrix_power(m,2)%3
    assert np.array_equal(m@mi%3,np.eye(3,dtype=int))
    g = E.copy()
    g[1:4,1:4],g[4:,4:] = m,mi.T
    mats.append(g)
w = -E[[0,4,5,6,1,2,3]]
der = np.column_stack([2*cross(E[1],v) for v in E])
mats += [w,(E+der+2*der@der)%3]
for g in mats:
    assert np.array_equal(q(vec@g.T),q(vec))
    for x,y in product(E,repeat=2):
        assert np.array_equal(g@cross(x,y)%3,cross(g@x,g@y))
gens = [proj(vec@g.T).astype(np.uint16) for g in mats]
d = len(vec)
e = np.arange(d,dtype=np.uint16)
assert all(np.array_equal(np.sort(s),e) for s in gens)
p0 = int(proj(E[0]))
T = np.zeros((d,d),dtype=np.uint16)
T[p0] = e
O,found = [p0],{p0}
for f in O:
    for s in gens:
        j = int(s[f])
        if j not in found:
            found.add(j)
            O.append(j)
            T[j] = s[T[f]]
assert len(O)==378
O = np.array(O,dtype=int)
Ti = np.zeros_like(T)
Ti[O[:,None],T[O]] = e

hg = gens[:3]
entries, keys = [e], {e.tobytes()}
for g in entries:
    for s in hg:
        v = s[g]
        ky = v.tobytes()
        if ky not in keys:
            keys.add(ky)
            entries.append(v)
assert len(entries)==11232
hp = np.array(entries)
del entries,keys
H,G = len(hp),len(O)*len(hp)
assert G == 4245696
B,stab = [],np.arange(H)
while len(stab)>1:
    b = int(np.argmin(np.count_nonzero(hp[stab]==e,axis=0)))
    B.append(b)
    stab = stab[hp[stab,b]==b]
B = np.array(B)
assert len(B)<=5
def code(y):
    w = np.zeros(y.shape[:-1],dtype=np.uint64)
    for i in range(len(B)):
        w = (w<<11) | y[...,i].astype(np.uint64)
    return w
hk = code(hp[:,B])
sort = np.argsort(hk)
hk,hp = hk[sort],hp[sort]
assert np.all(hk[1:]>hk[:-1])
def hid(y):
    w = code(y)
    j = np.searchsorted(hk,w)
    assert np.all(j<H) and np.array_equal(hk[j],w)
    return j
hi = np.empty_like(hp)
hi[np.arange(H)[:,None],hp] = e
ih = hid(hi[:,B])
del hi
identity = int(hid(e[B]))
for s in gens:
    for f in O:
        h = Ti[s[f]][s[T[f]]]
        assert np.array_equal(hp[hid(h[B])],h)
print("G2(3): Schreier group order",G,"H",H,"base",B.tolist(),flush=True)

def setorbit(start):
    start = tuple(sorted(map(int,start)))
    items,seen = [start],{start}
    for v in items:
        for s in gens:
            y = tuple(sorted(int(s[j]) for j in v))
            if y not in seen:
                seen.add(y)
                items.append(y)
    return np.array(items,dtype=np.uint16)

def perp(x,y):
    return q(x+y)==(q(x)+q(y))%3
x = vec[np.flatnonzero(q(vec)==1)[0]]
y = next(y for y in vec if q(y)==1 and perp(x,y))
z = cross(x,y)
t = next(t for t in vec if q(t)==1 and all(perp(t,k) for k in (x,y,z)))
frame = setorbit(proj([x,y,z,t,cross(x,t),cross(y,t),cross(z,t)]))
hexlines = setorbit(proj([E[1],E[5],E[1]+E[5],E[1]-E[5]]))
assert len(frame)==3159 and len(hexlines)==364
ptsets = [np.flatnonzero(q(vec)==v) for v in (0,1,2)]
degrees = tuple(map(len,ptsets+[hexlines,frame]))
print("Action degrees (singular points, norm-one, norm-two, hexagon lines, octonion frames):",degrees)

anchors, tables, masses, reps = [], [], [], []
owner = np.full(d,-1,dtype=int)
tr = np.zeros(d,dtype=int)
offset = 0
for f in sorted(O):
    if owner[f]>=0:
        continue
    orbitf,first = np.unique(hp[:,f],return_index=True)
    owner[orbitf] = len(anchors)
    tr[orbitf] = first
    anchors.append(f)
    K = np.flatnonzero(hp[:,f]==f)
    assert len(orbitf)*len(K)==H
    kg,left,closed = [],[],{identity}
    for k in K:
        if int(k) in closed:
            continue
        kg.append(k)
        left.append(hid(hp[k][hp[:,B]]))
        todo = deque(closed)
        while todo:
            v = todo.popleft()
            for step in left:
                w = int(step[v])
                if w not in closed:
                    closed.add(w)
                    todo.append(w)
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
    tables.append(offset+lbl)
    masses.extend((len(orbitf)*np.bincount(lbl)).tolist())
    reps.extend((f,int(h)) for h in first)
    offset += cnt
mass = np.array(masses)
tables = np.array(tables)
af = np.array(anchors)[owner]
assert int(mass.sum())==G
def hclasses(act):
    f = act(np.array([[p0]]))[:,0]
    h = tr[f]
    y = hp[ih[h,None],act(hp[h[:,None],B])]
    return tables[owner[f],hid(Ti[af[f,None],y])]
gclass = np.full(len(mass),-1,dtype=int)
RR,products = [],[]
row = O[:,None]
for i,(f,h) in enumerate(reps):
    if gclass[i]>=0:
        continue
    g = T[f][hp[h]]
    def conj(v):
        return Ti[row,g[T[row,v]]]
    ids,mult = np.unique(hclasses(conj),return_counts=True)
    assert i in ids and np.all(gclass[ids]==-1)
    gclass[ids] = len(RR)
    size = int(mass[ids].sum())
    assert H%int(mass[i])==0
    c = H//int(mass[i])*int(mult[ids==i][0])
    assert size*c==G
    fixed = [int(np.count_nonzero(g[P]==P)) for P in ptsets]
    for P in (hexlines,frame):
        fixed.append(int(np.count_nonzero(np.all(np.sort(g[P],axis=1)==P,axis=1))))
    order,u = 1,g
    while not np.array_equal(u,e):
        u = g[u]
        order += 1
        assert order<=50
    # Encode the actual projective linear map by canonical ternary columns.
    # The images of e_i+e_0 determine all relative column signs.
    v = vec[g[proj(E)]].copy()
    for j in range(1,7):
        if proj(v[0]+v[j]) != g[proj(E[0]+E[j])]:
            v[j] = -v[j]
        assert proj(v[0]+v[j]) == g[proj(E[0]+E[j])]
    assert np.array_equal(proj(vec@v),g)
    RR.append((order,c,size,tuple(fixed),tuple((v%3@pw).tolist())))
    products.append(np.unique(hclasses(lambda v:g[conj(v)])))
assert np.all(gclass>=0) and sum(r[2] for r in RR)==G
assert all(sum(r[2]*r[3][j] for r in RR)==G for j in range(len(degrees)))
edge = [set(map(int,gclass[a])) for a in products]
for j,r in enumerate(RR):
    if r[0]==1:
        continue
    seen,todo = {j},[j]
    for k in todo:
        for v in edge[k]-seen:
            seen.add(v)
            todo.append(v)
    assert sum(RR[k][2] for k in seen)>G//2
print("Simplicity verified. Class-size sum",sum(r[2] for r in RR))
for j,r in enumerate(RR,1):
    print("class",j,"order",r[0],"C",r[1],"fix",r[3],"columns",r[4])
for j,dg in enumerate(degrees):
    zeros = [(k,r[1]) for k,r in enumerate(RR,1) if r[3][j]==0]
    D = sum(G//c for _,c in zeros)
    print("RESULT",dg,"D",D,"delta",Fraction(D,G),"gap",325*D-89*G,"zero (local ID,C)",zeros)
```
