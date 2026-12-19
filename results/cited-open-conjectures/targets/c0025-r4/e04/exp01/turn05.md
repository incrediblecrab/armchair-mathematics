```python
import numpy as np
from fractions import Fraction
from functools import lru_cache

N, n = 17971200, 1755
I = np.arange(n, dtype=np.uint16)
rng = np.random.default_rng(349278)
columns = [
"3 2 4 28 650 20 440 880 2008100 600 400 800 11000 a6000 84000 8000 10000 a0000 140000 80000 100000 200000 c00000 800000 1008000 2000000",
"1 16 1c 18 10 160 1c0 180 100 200 1002c00 1003800 3000 2000 4000 58000 70000 60000 40000 580000 700000 600000 400000 800000 1000000 2001000",
"2 1 4 20 400 8 200 800 8000 40 10 80 10000 80000 20000 100 1000 4000 100000 2000 40000 200000 800000 400000 3000000 2000000",
"1 10 8 4 2 100 80 40 20 200 2000 1000 800 400 4000 40000 20000 10000 8000 400000 200000 100000 80000 800000 1000000 2000000"]
M = [[int(v,16) for v in s.split()] for s in columns]
def act(m,v):
    u = 0
    while v:
        b = v & -v
        u ^= m[b.bit_length()-1]
        v ^= b
    return u
orb = [8388608]
index = {orb[0]:0}
outer = [[] for _ in M]
for v in orb:
    for m,L in zip(M,outer):
        w = act(m,v)
        if w not in index:
            index[w] = len(orb)
            orb.append(w)
        L.append(index[w])
assert len(orb)==n
outer = np.array(outer,dtype=I.dtype)
def inv(a):
    b = np.empty_like(a)
    b[a] = I
    return b
def pw(a,e):
    b = I
    while e:
        if e&1:
            b = b[a]
        a = a[a]
        e >>= 1
    return b
com = [a[b[inv(a)[inv(b)]]] for i,a in enumerate(outer) for b in outer[:i]]
pool = com + [a[c[inv(a)]] for a in outer for c in com]
def word():
    p = I
    for j in rng.integers(len(pool),size=30):
        p = p[pool[j]]
    return p
gens = [word() for _ in range(4)]
T = [None]*n
T[0] = I
orbit = [0]
for v in orbit:
    for a in gens:
        w = a[v]
        if T[w] is None:
            T[w] = a[T[v]]
            orbit.append(w)
assert len(orbit)==n
T = np.array(T)
U = np.array([inv(a) for a in T])
def point_closure(gs):
    L = [I]
    S = {I.tobytes()}
    for h in L:
        for a in gs:
            b = a[h]
            k = b.tobytes()
            if k not in S:
                S.add(k)
                L.append(b)
                assert len(L)<=10240
    return L,S
hg = []
L,S = point_closure(hg)
for v in range(n):
    for a in gens:
        h = U[a[v]][a[T[v]]]
        if h.tobytes() not in S:
            hg.append(h)
            L,S = point_closure(hg)
    if len(L)==10240:
        break
assert len(L)*n==N
P = np.array(L)
del L,S
base = np.array([0,87,11])
lookup = np.full((n,n),-1,dtype=np.int16)
lookup[P[:,87],P[:,11]] = np.arange(len(P))
assert np.count_nonzero(lookup>=0)==len(P)
def ids(x):
    w = x[:,0]
    v = U[w[:,None],x[:,1:]]
    h = lookup[v[:,0],v[:,1]]
    assert np.all(h>=0)
    return w.astype(np.int32)*len(P)+h
def decode(d):
    return T[(d//len(P))[:,None],P[d%len(P)]]
def closure(gs,cap):
    front = base[None,:]
    seen = np.zeros(N,dtype=bool)
    seen[ids(front)] = True
    pieces = [front]
    count = 1
    while len(front):
        y = np.concatenate([a[front] for a in gs])
        d,ix = np.unique(ids(y),return_index=True)
        take = ~seen[d]
        front = y[ix[take]]
        seen[d[take]] = True
        count += len(front)
        if count>cap:
            return None
        pieces.append(front)
    return np.concatenate(pieces)
@lru_cache(maxsize=40)
def sorted_column(v):
    col = P[:,v]
    ix = np.argsort(col)
    return ix,np.searchsorted(col[ix],np.arange(n+1))
def trans(x,y):
    ix,cuts = sorted_column(int(x[0]))
    want = U[I,y]
    counts = cuts[want+1]-cuts[want]
    w = np.repeat(I,counts)
    h = (np.concatenate([ix[cuts[z]:cuts[z+1]] for z in want[counts!=0]])
         if len(w) else np.empty(0,dtype=int))
    for b in base[1:]:
        keep = T[w,P[h,x[b]]] == y[T[w,P[h,b]]]
        w,h = w[keep],h[keep]
    return w,h
def transporters(x,y):
    w,h = trans(x,y)
    return T[w[:,None],P[h]]
def order(a):
    v = base
    for j in range(1,17):
        v = a[v]
        if np.array_equal(v,base):
            return j
    raise AssertionError("unexpected order")
def signature(a):
    e = order(a)
    return (e,)+tuple(int(np.count_nonzero(pw(a,j)==I))
                      for j in range(1,e) if e%j==0)
R,C,sigs = [I],[N],[(1,)]
mass = 1
while mass<N:
    x = T[rng.integers(n)][P[rng.integers(len(P))]]
    e = order(x)
    for k in range(1,e):
        if e%k:
            continue
        y = pw(x,k)
        s = signature(y)
        if any(s==t and len(trans(y,r)[0]) for t,r in zip(sigs,R)):
            continue
        c = len(trans(y,y)[0])
        assert c and N%c==0
        C.append(c)
        R.append(y)
        sigs.append(s)
        mass += N//c
assert mass==N
ix = sorted(range(len(R)),key=lambda i:(sigs[i],C[i]))
R,C,sigs = ([L[i] for i in ix] for L in (R,C,sigs))
sizes = [N//c for c in C]
def class_id(r):
    s = signature(r)
    opts = [i for i,t in enumerate(sigs) if s==t]
    if len(opts)==1:
        return opts[0]
    return next(i for i in opts if len(trans(r,R[i])[0]))
def summarize(H3):
    d = ids(H3)
    ix = np.argsort(d)
    sd = d[ix]
    m = len(d)
    assert len(np.unique(sd))==m
    H = decode(d)
    rows = np.arange(m)[:,None]
    pre = np.column_stack([np.argmax(H==b,axis=1) for b in base])
    seen = np.zeros(m,dtype=bool)
    hits = [0]*len(R)
    for j,r in enumerate(H):
        if seen[j]:
            continue
        ck = np.unique(ids(H[rows,r[pre]]))
        pos = np.searchsorted(sd,ck)
        assert np.all(pos<m) and np.array_equal(sd[pos],ck)
        members = ix[pos]
        assert not np.any(seen[members])
        seen[members] = True
        hits[class_id(r)] += len(members)
    assert sum(hits)==m and hits[0]==1
    assert all(c*a%m==0 for c,a in zip(C,hits))
    marks = [c*a//m for c,a in zip(C,hits)]
    assert sum(v*f for v,f in zip(sizes,marks))==N
    omit = [i for i,f in enumerate(marks) if not f]
    D = sum(sizes[i] for i in omit)
    return D,[(i,sigs[i][0],sizes[i]) for i in omit]

# Traverse both complete involution classes.
gi = [inv(a) for a in gens]
invol = []
for r,c,s in zip(R,C,sigs):
    if s[0]!=2:
        continue
    L = [r]
    seen = {r[base].tobytes()}
    for t in L:
        for a,ai in zip(gens,gi):
            k = a[t[ai[base]]].tobytes()
            if k not in seen:
                seen.add(k)
                L.append(a[t[ai]])
    assert len(L)==N//c
    invol.extend(L)
print("Involutions available:",len(invol),flush=True)

for p,targets in [
    (5,  {360: ("A6",{1,2,3,4,5})}),
    (13, {5616: ("L3(3)",{1,2,3,4,6,8,13}),
          7800: ("L2(25)",{1,2,3,4,5,6,12,13})})]:
    q = next(r for r,s in zip(R,sigs) if s[0]==p)
    qp = [pw(q,j) for j in range(p)]
    B = np.concatenate([transporters(q,u) for u in qp[1:]])
    assert len(B)=={5:200,13:78}[p]
    rows = np.arange(len(B))[:,None]
    pre = np.array([inv(b)[base] for b in B])
    covered = set()
    found = {m:[] for m in targets}
    orbits = 0
    for t in invol:
        if t[base].tobytes() in covered:
            continue
        bt = B[rows,t[pre]]
        covered.update(v.tobytes() for v in bt)
        orbits += 1
        cand = set(targets)
        for j in range(1,(p+1)//2):
            o = order(qp[j][t])
            cand = {m for m in cand if o in targets[m][1]}
        if not cand:
            continue
        v = I
        for j in rng.integers(1,p,size=40):
            v = v[qp[j][t]]
            o = order(v)
            cand = {m for m in cand if o in targets[m][1]}
            if not cand:
                break
        if not cand:
            continue
        K = closure([q,t],max(cand))
        if K is None or len(K) not in cand:
            continue
        m = len(K)
        btids = ids(bt)
        if any(np.isin(btids,old).any() for old in found[m]):
            continue
        dk = ids(K)
        found[m].append(dk)
        # Sylow conjugacy: N_G(K) = K (N_G(K) intersect N_G(<q>)).
        normB = B[np.isin(btids,dk)]
        cosets = []
        previous = set()
        for b in normB:
            if b[base].tobytes() in previous:
                continue
            bK = b[K]
            cosets.append(bK)
            previous.update(x.tobytes() for x in bK)
        H = np.concatenate(cosets)
        D,omit = summarize(H)
        print(targets[m][0],"core class",len(found[m]),
              "generators on base: q =",q[base].tolist(),"t =",t[base].tolist(),
              "|N_G(core)|",len(H),"degree",N//len(H),"D",D,
              "delta",Fraction(D,N),"omitted (ID,order,size)",omit,flush=True)
    assert len(covered)==len(invol)
    print("Exhausted",orbits,"N_G(<q>)-orbits on involutions for p =",p,
          "; distinct G-classes:",{targets[m][0]:len(v) for m,v in found.items()},
          flush=True)
```
