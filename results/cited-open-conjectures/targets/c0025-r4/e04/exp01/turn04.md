```python
import numpy as np
from fractions import Fraction

# Self-contained: no files from earlier runs are needed.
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
    ans = 0
    while v:
        b = v & -v
        ans ^= m[b.bit_length()-1]
        v ^= b
    return ans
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

def closure(gs,cap):
    L = [I]
    S = {I.tobytes()}
    for h in L:
        for a in gs:
            b = a[h]
            k = b.tobytes()
            if k not in S:
                if len(L)==cap:
                    return None,None
                S.add(k)
                L.append(b)
    return L,S
hg = []
L,S = closure([],10240)
for v in range(n):
    for a in gens:
        h = U[a[v]][a[T[v]]]
        if h.tobytes() not in S:
            hg.append(h)
            L,S = closure(hg,10240)
            assert L is not None
    if len(L)==10240:
        break
assert len(L)*n==N
P = np.array(L)
del L,S
base = [0]
sub = P
while len(sub)>1:
    b = int(np.argmin(np.sum(sub==I,axis=0)))
    base.append(b)
    sub = sub[sub[:,b]==b]
base = np.array(base)
assert len(base)==3
print("Derived-group order",N,"base",base.tolist(),flush=True)

from functools import lru_cache
@lru_cache(maxsize=40)
def sorted_column(v):
    col = P[:,v]
    ix = np.argsort(col)
    return ix,np.searchsorted(col[ix],np.arange(n+1))
def trans(x,y):
    # All T[w] P[h] that conjugate x to y, testing equality on the base.
    assert not np.array_equal(x,I)
    ix,cuts = sorted_column(int(x[0]))
    want = U[I,y]
    counts = cuts[want+1]-cuts[want]
    ws = np.repeat(I,counts)
    hs = (np.concatenate([ix[cuts[z]:cuts[z+1]] for z in want[counts!=0]])
          if len(ws) else np.empty(0,dtype=int))
    for b in base[1:]:
        keep = T[ws,P[hs,x[b]]] == y[T[ws,P[hs,b]]]
        ws,hs = ws[keep],hs[keep]
    return ws,hs
def transporters(x,y):
    w,h = trans(x,y)
    return T[w[:,None],P[h]]
def order(a):
    s = base
    for k in range(1,17):
        s = a[s]
        if np.array_equal(s,base):
            return k
    raise AssertionError("element order exceeds 16")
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
    ids = [i for i,t in enumerate(sigs) if s==t]
    if len(ids)==1:
        return ids[0]
    return next(i for i in ids if len(trans(r,R[i])[0]))
def keys(x):
    a = x.astype(np.int64)
    return (a[:,0]*n+a[:,1])*n+a[:,2]
def summarize(name,H):
    H = np.asarray(H)
    m = len(H)
    rows = np.arange(m)[:,None]
    k = keys(H[:,base])
    ix = np.argsort(k)
    sk = k[ix]
    assert len(np.unique(sk))==m
    pre = np.column_stack([np.argmax(H==b,axis=1) for b in base])
    assert np.all(H[rows,pre]==base)
    seen = np.zeros(m,dtype=bool)
    hits = [0]*len(R)
    for j,r in enumerate(H):
        if seen[j]:
            continue
        ck = np.unique(keys(H[rows,r[pre]]))
        pos = np.searchsorted(sk,ck)
        assert np.all(pos<m) and np.array_equal(sk[pos],ck)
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
    print(name,"|H|",m,"degree",N//m,"D",D,"delta",Fraction(D,N),
          "omitted (class ID, order, size)",[(i,sigs[i][0],sizes[i]) for i in omit],
          flush=True)
    return D

assert summarize("point stabilizer",P)==7424000
rem = set(range(n))
suborbits = []
while rem:
    o = set(map(int,P[:,min(rem)]))
    rem -= o
    suborbits.append(sorted(o))
near, = [o for o in suborbits if len(o)==10]
b = near[0]
c, = set(near).intersection(map(int,T[b,near]))
line = np.array([0,b,c])
def line_group():
    parts = []
    for w in line:
        mask = np.all(np.isin(T[w][P[:,line]],line),axis=1)
        parts.append(T[w][P[mask]])
    return np.concatenate(parts)
assert summarize("line stabilizer",line_group())==4921344

def rep(e):
    return next(r for r,s in zip(R,sigs) if s[0]==e)
f = rep(5)
E = [a for a in transporters(f,f) if order(a) in (1,5)]
fp = {pw(f,i).tobytes() for i in range(5)}
y = next(a for a in E if a.tobytes() not in fp)
assert len(E)==25 and np.array_equal(f[y],y[f])
assert len({pw(f,i)[pw(y,j)].tobytes() for i in range(5) for j in range(5)})==25
# E is the unique Sylow 5-subgroup of the order-50 centralizer of each u in E-{1}.
five = np.concatenate([transporters(f,u) for u in E if order(u)==5])
assert len(five)==1200
summarize("N_G(5^2)",five)
del five

# Recover the two types of 13-containing maximal subgroup. Filter proposed
# generators by orders of words; accept only after exact subgroup enumeration.
z = rep(13)
zp = [pw(z,j) for j in range(13)]
zkeys = {a[base].tobytes() for a in zp}
inverter = transporters(z,zp[-1])[0]
families = {
    "L3(3):2": (5616,{1,2,3,4,6,8,13}),
    "L2(25)": (7800,{1,2,3,4,5,6,12,13})
}
done = set()
gi = [inv(a) for a in gens]
def conj_class(x):
    L = [x]
    seen = {x[base].tobytes()}
    for h in L:
        for a,ai in zip(gens,gi):
            k = a[h[ai[base]]].tobytes()
            if k not in seen:
                seen.add(k)
                L.append(a[h[ai]])
    return L
for r,cc,s in zip(R,C,sigs):
    if s[0]!=2 or len(done)==2:
        continue
    L = conj_class(r)
    assert len(L)==N//cc
    covered = set()
    for t in L:
        key = t[base].tobytes()
        if key in covered:
            continue
        covered.update(zp[j][t[zp[-j][base]]].tobytes() for j in range(13))
        if t[z[t[base]]].tobytes() in zkeys:
            continue
        cand = set(families)-done
        for j in range(1,7):
            o = order(zp[j][t])
            cand = {h for h in cand if o in families[h][1]}
            if not cand:
                break
        if not cand:
            continue
        v = I
        for j in rng.integers(1,13,size=60):
            v = v[zp[j][t]]
            o = order(v)
            cand = {h for h in cand if o in families[h][1]}
            if not cand:
                break
        for name in sorted(cand):
            target = families[name][0]
            K,_ = closure([z,t],target)
            if K is None or len(K)!=target:
                continue
            if name=="L3(3):2":
                K,_ = closure([z,t,inverter],11232)
                assert K is not None and len(K)==11232
            summarize(name,K)
            done.add(name)
            del K
        if len(done)==2:
            break
print("13-containing types constructed:",sorted(done),flush=True)
```
