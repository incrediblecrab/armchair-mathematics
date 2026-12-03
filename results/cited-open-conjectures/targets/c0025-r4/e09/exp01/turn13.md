```python
from pathlib import Path
from collections import Counter
from fractions import Fraction
from math import lcm, prod
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

# Co3 on its 276 equiangular lines. The two-graph is the switching
# class of the McLaughlin graph with one isolated vertex appended.
rng = np.random.default_rng(20261213)
def group(ps):
    return PermutationGroup([Permutation(p.tolist()) for p in ps])

def isomorphism(A,B,x=None,y=None):
    n = len(A)
    assert np.all(A.sum(axis=1)==A[0].sum()) and np.all(B.sum(axis=1)==A[0].sum())
    a,b = (np.nonzero(C)[1].reshape(n,-1) for C in (A,B))
    def rec(u,v):
        while True:
            au = np.column_stack((u,np.sort(u[a],axis=1)))
            av = np.column_stack((v,np.sort(v[b],axis=1)))
            _,w = np.unique(np.vstack((au,av)),axis=0,return_inverse=True)
            uu,vv = w[:n],w[n:]
            cu,cv = (np.bincount(z,minlength=2*n) for z in (uu,vv))
            if not np.array_equal(cu,cv):
                return None
            stable = np.count_nonzero(cu)==len(np.unique(u))
            u,v = uu,vv
            if stable:
                break
        if max(cu)==1:
            g = np.argsort(v)[u].astype(np.uint16)
            assert np.array_equal(A,B[np.ix_(g,g)])
            return g
        col = min((int(cu[i]),i) for i in np.flatnonzero(cu>1))[1]
        i = int(np.flatnonzero(u==col)[0])
        mark = max(u)+1
        uu = u.copy()
        uu[i] = mark
        for j in rng.permutation(np.flatnonzero(v==col)):
            vv = v.copy()
            vv[j] = mark
            g = rec(uu,vv)
            if g is not None:
                return g
        return None
    u,v = np.zeros(n,dtype=int),np.zeros(n,dtype=int)
    if x is not None:
        u[x]=v[y]=1
    return rec(u,v)

artifact = Path("mcl-hv_8ox28/graph.npz")
if artifact.is_file():
    with np.load(artifact,allow_pickle=False) as data:
        A = data["adj"]
        hs = list(data["gens"])+[data["outer"]]
else:
    def cyc(*cc):
        p = list(range(24))
        for c in cc:
            for i,j in zip(c,c[1:]+c[:1]):
                p[i-1]=j-1
        return Permutation(p)
    g24 = [cyc(tuple(range(1,24))),
           cyc((3,17,10,7,9),(4,13,14,19,5),(8,18,11,12,23),(15,20,22,21,16)),
           cyc((1,24),(2,23),(3,12),(4,16),(5,18),(6,10),
               (7,20),(8,14),(9,21),(11,17),(13,22),(15,19))]
    def move(g,s):
        return sum(1<<g[i] for i in range(len(g)) if s>>i&1)
    for ex in [(0,1,5,6,7,9,11),(0,2,4,5,6,10,11)]:
        poly = sum(1<<i for i in ex)
        code = [0]
        for i in range(12):
            code += [w^(poly<<i) for w in code]
        O = {w|((w.bit_count()%2)<<23) for w in code if w.bit_count() in (7,8)}
        if len(O)==759 and all(move(g.array_form,w) in O for g in g24 for w in O):
            break
    else:
        raise ArithmeticError("Golay coordinate labelling")
    low = (1<<22)-1
    blocks = sorted(w&low for w in O if w>>22==3)+sorted(w&low for w in O if w>>22==2)
    ix = {w:22+i for i,w in enumerate(blocks)}
    A = np.zeros((275,275),dtype=np.uint8)
    for i,w in enumerate(blocks):
        for j in range(22):
            A[j,i+22]=((w>>j)&1)^(i<77)
        for j,v in enumerate(blocks[:i]):
            A[j+22,i+22]=(v&w).bit_count()==(0 if i<77 else 3 if j<77 else 1)
    A |= A.T.copy()
    _,sgs = PermutationGroup(g24).schreier_sims_incremental(base=[23,22])
    m = [g.array_form for g in sgs if g(23)==23 and g(22)==22]
    hs = [np.array(g[:22]+[ix[move(g,w)] for w in blocks],dtype=np.uint16) for g in m]
    for _ in range(20):
        if group(hs).order()==1796256000:
            break
        hs.append(isomorphism(A,A,0,22))

S = np.pad(A,((0,1),(0,1)))
Y = S^S[0,:,None]^S[0,None,:]
assert not np.any(Y[0]) and np.all(Y[1:].sum(axis=1)==112)
v = isomorphism(A,Y[1:,1:])
assert v is not None
sw = np.array([int(j)+1 for j in v]+[0],dtype=np.uint16)
assert np.array_equal(S,Y[np.ix_(sw,sw)])
hs = [np.r_[g,np.uint16(275)].astype(np.uint16) for g in hs]
Hgroup = group(hs)
G = group(hs+[sw])
nh,N = int(Hgroup.order()),int(G.order())
assert nh==1796256000 and N==495766656000==276*nh and G.is_transitive()
print("Co3 order and exact stabilizer order:",N,nh,flush=True)

# Compute all classes of the actual point stabilizer McL:2, including
# its outer coset. Rooted orbit data give the ambient mass of each
# fixed-point count: |{g : fix(g)=f}| = 276*m_f/f for f>0.
ident = np.arange(276,dtype=np.uint16)
tr = Hgroup.basic_transversals
k = min(range(len(tr)+1),key=lambda j:max(prod(map(len,tr[:j])),prod(map(len,tr[j:]))))
def expand(factors):
    a=ident[None,:]
    for s in factors:
        ps=np.array([p.array_form for p in s.values()],dtype=np.uint16)
        a=a[:,ps].reshape(-1,276)
    return a
T,H = expand(tr[:k]),expand(tr[k:])
def inverse(A):
    ai=np.empty_like(A)
    ai[np.arange(len(A))[:,None],A]=ident
    return ai
TI,HI = inverse(T),inverse(H)
B=np.asarray(Hgroup.base)
it,ih=np.arange(len(T))[:,None],np.arange(len(H))[:,None]
def pack(y):
    return np.ascontiguousarray(y).view(np.dtype("V"+str(2*len(B)))).ravel()
def matches(s,x):
    i=np.minimum(np.searchsorted(s,x),len(s)-1)
    return int(np.count_nonzero(s[i]==x))
def signature(g):
    g=g.tolist()
    used=bytearray(len(g))
    cc=Counter()
    for i in range(len(g)):
        j,k=i,0
        while not used[j]:
            used[j]=1
            j=g[j]
            k+=1
        if k:
            cc[k]+=1
    return tuple(sorted(cc.items()))
orbs,rows={},[]
covered=0
def add(g):
    global covered
    st=signature(g)
    ts=pack(TI[it,g[T[:,B]]])
    if any(matches(orb,ts) for orb in orbs.get(st,())):
        return False
    orb=np.unique(pack(H[ih,g[HI[:,B]]]))
    assert len(H)%len(orb)==0
    cen=len(H)//len(orb)*matches(orb,ts)
    assert cen and nh%cen==0
    size=nh//cen
    orbs.setdefault(st,[]).append(orb)
    rows.append((g.copy(),lcm(*(k for k,m in st)),dict(st)[1],size))
    covered+=size
    assert covered<=nh
    return True
add(ident)
for i in range(7000):
    if covered==nh:
        break
    g=hs[i] if i<len(hs) else T[rng.integers(len(T)),H[rng.integers(len(H))]]
    if add(g):
        h=g
        for j in range(2,rows[-1][1]):
            h=g[h]
            add(h)
assert covered==nh
m=Counter()
for g,o,f,s in rows:
    m[f]+=s
hist={}
for f,s in m.items():
    hist[f],r=divmod(276*s,f)
    assert not r
D=N-sum(hist.values())
hist[0]=D
assert sum(hist.values())==N and sum(f*s for f,s in hist.items())==N
assert sum(f*(f-1)*s for f,s in hist.items())==N
print("McL:2 class count and sum:",len(rows),covered)
print("Stabilizer histogram:",sorted(m.items()))
print("Co3 fixed-point histogram:",sorted(hist.items()))
print("Co3 degree 276 D",D,"delta",Fraction(D,N),"margin",325*D-89*N)
```

