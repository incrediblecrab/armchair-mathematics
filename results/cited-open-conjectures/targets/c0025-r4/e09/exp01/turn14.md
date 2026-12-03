```python
from collections import Counter
from fractions import Fraction
from math import lcm
import numpy as np

# Resolve the nonparabolic G2(3) embeddings with candidate stabilizers
# PSL2(13) and 2^3:PSL3(2), by constructing the subgroups inside G.
rng = np.random.default_rng(20261214)
I = np.eye(7,dtype=np.int8)
def mul(a,b):
    return (a@b)%3
def roots(chains):
    e,f = np.zeros_like(I),np.zeros_like(I)
    for chain in chains:
        for i,(u,v) in enumerate(zip(chain,chain[1:])):
            f[v,u],e[u,v] = i+1,len(chain)-1-i
    return [(I+x+2*mul(x,x))%3 for x in (e,f)]
xa,ya = roots([(0,1),(2,3,4),(5,6)])
xb,yb = roots([(1,2),(4,5)])
gens = [xa,ya,xb,yb]
def pw(g,k):
    r = I
    while k:
        if k&1:
            r = mul(r,g)
        g = mul(g,g)
        k >>= 1
    return r
wa = mul(mul(xa,pw(ya,2)),xa)
hg = [xa,xb,yb,mul(wa,wa)]
def norm(x):
    j = np.argmax(x!=0,axis=-1)[...,None]
    return x*np.take_along_axis(x,j,axis=-1)%3
def closure(gs,limit):
    todo = [I]
    seen = {I.tobytes()}
    for h in todo:
        for s in gs:
            g = mul(s,h)
            key = g.tobytes()
            if key not in seen:
                seen.add(key)
                if len(seen)>limit:
                    return None
                todo.append(g)
    return np.array(todo)
T = [I]
seen = {I[:,0].tobytes()}
for g in T:
    for s in gens:
        h = mul(s,g)
        k = norm(h[:,0]).tobytes()
        if k not in seen:
            seen.add(k)
            T.append(h)
T = np.array(T)
H = closure(hg,11664)
N = len(T)*len(H)
assert (len(T),len(H),N)==(364,11664,4245696)
from itertools import product
for vals in product((1,2),repeat=3):
    diag = np.array((1,*vals,vals[1],vals[0],1),dtype=np.int8)
    form = np.diag(diag)[:,::-1]
    if all(np.array_equal(mul(g.T,mul(form,g)),form) for g in gens):
        break
else:
    raise ArithmeticError("invariant form")
def inv(g):
    return (g[...,::-1,::-1].swapaxes(-2,-1)*diag[:,None]*diag[None,:])%3
TI,HI = inv(T),inv(H)
assert np.all(mul(T,TI)==I) and np.all(mul(H,HI)==I)

rad = 3**np.arange(7)
V = (np.arange(2187)[:,None]//rad%3).astype(np.int8)
TP = (mul(V,T.transpose(0,2,1))@rad).astype(np.uint16)
P = norm(T[:,:,0])
ix = np.full(2187,-1,dtype=np.int32)
ix[P@rad] = np.arange(364)
def signature(g):
    p = ix[norm(mul(P,g.T))@rad].tolist()
    vis = bytearray(len(p))
    cc = Counter()
    for i in range(len(p)):
        j,k = i,0
        while not vis[j]:
            vis[j]=1
            j=p[j]
            k+=1
        if k:
            cc[k]+=1
    return tuple(sorted(cc.items()))
def transporter(x,y):
    # Return every g with gx=yg. First compare on one vector to prune
    # candidates; then check all seven basis vectors without hashing.
    v = rng.integers(3,size=7,dtype=np.int8)
    xv = mul(H,mul(x,v))@rad
    hv = mul(H,v)@rad
    yp = mul(V,y.T)@rad
    ans = []
    for i in range(0,len(T),16):
        t = TP[i:i+16]
        j,k = np.nonzero(t[:,xv]==yp[t[:,hv]])
        cand = mul(T[j+i],H[k])
        ans.extend(cand[np.all(mul(cand,x)==mul(y,cand),axis=(1,2))])
    return np.asarray(ans,dtype=np.int8).reshape(-1,7,7)

by_sig,rows = {},[]
def identify(g):
    sig = signature(g)
    ts = [a.tobytes() for a in mul(mul(TI,g),T)]
    for orb,i in by_sig.get(sig,()):
        if any(a in orb for a in ts):
            return i
    orb = {a.tobytes() for a in mul(mul(HI,g),H)}
    cen = (len(H)//len(orb))*sum(a in orb for a in ts)
    assert len(H)%len(orb)==N%cen==0
    i = len(rows)
    rows.append((lcm(*(k for k,m in sig)),N//cen))
    by_sig.setdefault(sig,[]).append((orb,i))
    assert sum(s for _,s in rows)<=N
    return i
def randg():
    return mul(T[rng.integers(len(T))],H[rng.integers(len(H))])
identify(I)
x = None
while sum(s for o,s in rows)<N or x is None:
    g = randg()
    o = rows[identify(g)][0]
    if o==13:
        x = g
    for j in range(2,o):
        identify(pw(g,j))
print("G2(3) class count and sum:",len(rows),sum(s for o,s in rows),flush=True)

def certificate(K):
    ki = inv(K)
    left = {h.tobytes() for h in K}
    hit = set()
    while left:
        k = np.frombuffer(next(iter(left)),dtype=np.int8).reshape(7,7)
        hit.add(identify(k))
        orbit = {h.tobytes() for h in mul(mul(K,k),ki)}
        assert orbit<=left
        left.difference_update(orbit)
    miss = sorted(r for i,r in enumerate(rows) if i not in hit)
    D = sum(s for o,s in miss)
    return len(K),N//len(K),D,str(Fraction(D,N)),325*D-89*N,miss

# In PSL2(13) the normalizer of a Sylow 13 is 13:6. Its order-6
# element t acts by multiplication by 4, and the standard Weyl
# involution inverts t and has (wx)^3=1 for a suitable choice of w.
tt = transporter(x,pw(x,4))
assert len(tt)==13
t = tt[0]
assert rows[identify(t)][0]==6
subgroups = []
keys = set()
for w in transporter(t,inv(t)):
    if np.array_equal(pw(w,2),I) and np.array_equal(pw(mul(w,x),3),I):
        K = closure([x,t,w],1092)
        if K is not None and len(K)==1092:
            key = frozenset(h.tobytes() for h in K)
            if key not in keys:
                keys.add(key)
                subgroups.append(K)
print("Distinct subgroups of order 1092 through the chosen 13:6:",len(subgroups),flush=True)
assert subgroups
for K in subgroups:
    print("G2(3) order-1092 stabilizer: order, index, D, delta, margin, missed",certificate(K),flush=True)

# Every elementary abelian 2^3 can be conjugated to contain z since G
# has one involution class. Enumerate all such E inside C_G(z), then
# compute their full normalizers, not merely their centralizers.
z = pw(t,3)
C = transporter(z,z)
assert len(C)==576 and sum(o==2 for o,s in rows)==1
invol = [h for h in C if np.array_equal(pw(h,2),I)
         and not np.array_equal(h,I) and not np.array_equal(h,z)]
Es = {}
for i,u in enumerate(invol):
    zu = mul(z,u)
    for v in invol[i+1:]:
        if np.array_equal(v,zu) or not np.array_equal(mul(v,u),mul(u,v)):
            continue
        E = [I,z,u,zu,v,mul(z,v),mul(u,v),mul(zu,v)]
        key = frozenset(h.tobytes() for h in E)
        assert len(key)==8
        Es[key] = (u,v,E)
print("Rank-three elementary abelian groups through z:",len(Es),flush=True)
left = set(Es)
while left:
    key = next(iter(left))
    u,v,E = Es[key]
    normalizer = []
    conjugates = set()
    for y in E[1:]:
        # g y g^-1=z catalogues all conjugates of E through z.
        gs = C if np.array_equal(y,z) else transporter(y,z)
        assert len(gs)==len(C)
        gi = inv(gs)
        a,b,c = (mul(mul(gs,h),gi) for h in (z,u,v))
        for j,(aa,bb,cc) in enumerate(zip(a,b,c)):
            ab = mul(aa,bb)
            kk = frozenset(h.tobytes() for h in
                           (I,aa,bb,ab,cc,mul(aa,cc),mul(bb,cc),mul(ab,cc)))
            conjugates.add(kk)
            if kk==key:
                normalizer.append(gs[j])
    assert conjugates<=left
    left.difference_update(conjugates)
    K = np.array(normalizer)
    assert len({g.tobytes() for g in K})==len(K)
    assert N//len(K)*7==len(conjugates)*(N//len(C))
    print("G2(3) E-normalizer: order, index, D, delta, margin, missed",certificate(K),flush=True)
```
