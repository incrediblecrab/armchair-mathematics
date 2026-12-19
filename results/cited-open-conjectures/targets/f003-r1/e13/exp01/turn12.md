```python
from pathlib import Path
from collections import Counter
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

def inv(p):
    q=np.empty_like(p)
    q[p]=np.arange(len(p),dtype=p.dtype)
    return q
def orbits(ps):
    used=set()
    out=[]
    for i in range(len(ps[0])):
        if i in used: continue
        q=[i]; used.add(i)
        for j in q:
            for p in ps:
                k=int(p[j])
                if k not in used: used.add(k); q.append(k)
        out.append(np.asarray(q,dtype=np.int16))
    return out

existing=list(Path(".").glob("ru-cyclic-*/ru.npz"))
if existing:
    with np.load(existing[0],allow_pickle=False) as f:
        ru,A=f["gens"],f["A"]
else:
    packed=[
        [3,2,4,40,1616,32,1088,2176,33587456,1536,1024,2048,69632,679936,540672,32768,65536,655360,1310720,524288,1048576,2097152,12582912,8388608,16809984,33554432],
        [1,22,28,24,16,352,448,384,256,512,16788480,16791552,12288,8192,16384,360448,458752,393216,262144,5767168,7340032,6291456,4194304,8388608,16777216,33558528],
        [2,1,4,32,1024,8,512,2048,32768,64,16,128,65536,524288,131072,256,4096,16384,1048576,8192,262144,2097152,8388608,4194304,50331648,33554432],
        [1,16,8,4,2,256,128,64,32,512,8192,4096,2048,1024,16384,262144,131072,65536,32768,4194304,2097152,1048576,524288,8388608,16777216,33554432]]
    tables=[]
    for g in packed:
        ts=[]
        for j in range(0,26,8):
            t=np.zeros(1,dtype=np.uint32)
            for v in g[j:j+8]: t=np.r_[t,t^np.uint32(v)]
            ts.append(t)
        tables.append(ts)
    def act(t,v):
        return t[0][v&255]^t[1][v>>8&255]^t[2][v>>16&255]^t[3][v>>24]
    seen,layer={1},np.array([1],dtype=np.uint32)
    while len(layer):
        new=set(map(int,np.unique(np.concatenate([act(t,layer) for t in tables]))))-seen
        seen.update(new); layer=np.fromiter(new,dtype=np.uint32)
    pt=np.array(sorted(seen),dtype=np.uint32)
    pp=np.array([np.searchsorted(pt,act(t,pt)) for t in tables],dtype=np.int16)
    P=PermutationGroup([Permutation(p.tolist()) for p in pp])
    assert P.order()==35942400
    l2=np.array([P.coset_unrank(r).array_form for r in (34491509,2,18764967)],dtype=np.int16)
    assert l2[:,P.base].tolist()==[[494,129,1156,223,1229,1041,1142,1357],
                                    [2,1,19,22,11,24,91,59],[507,251,205,173,59,137,1147,61]]
    start=np.zeros(1755,dtype=np.uint8)
    for o in orbits(l2):
        if len(o)==390: start[o]=1
    blocks,ix,actions=[start],{np.packbits(start).tobytes():0},[]
    for v in blocks:
        row=[]
        for p in pp:
            y=v[inv(p)]
            key=np.packbits(y).tobytes()
            if key not in ix:
                ix[key]=len(blocks); blocks.append(y)
            row.append(ix[key])
        actions.append(row)
    assert len(blocks)==2304
    acts=np.array(actions,dtype=np.int16).T
    blocks=np.array(blocks,dtype=np.uint8)
    def lift(p,b): return np.r_[0,p+1,b+1756].astype(np.int16)
    H=np.array([lift(p,b) for p,b in zip(pp,acts)])
    L=np.array([lift(p,np.array([ix[v.tobytes()] for v in np.packbits(blocks[:,inv(p)],axis=1)]))
                for p in l2])
    au=[L[0],L[1],L[2][L[2]]]
    swap=np.full(4060,-1,dtype=np.int16)
    for r,s in [(0,1756),(1,3312),(4,921),(8,899),(1756,0),(1757,1279),
                (1763,2339),(1765,3367),(1766,2887),(1776,2155),(1810,3188)]:
        q=[r]; swap[r]=s
        for i in q:
            for p,b in zip(L,au):
                j=p[i]
                if swap[j]<0: swap[j]=b[swap[i]]; q.append(j)
                else: assert swap[j]==b[swap[i]]
    assert np.array_equal(np.sort(swap),np.arange(4060))
    ru=np.vstack((H,swap))
    # Only the infinity row and its translates are needed for the rank-three characters.
    A=None

N=145926144000
H=ru[:4]
n=4060
ids=np.arange(n,dtype=np.int16)
base=np.array([0,1,2,4,6,12,8,28,60])
rng=np.random.default_rng(20261212)

def trans(ps,roots):
    ts=np.empty((n,n),dtype=np.int16)
    ti=np.empty_like(ts)
    typ=np.full(n,-1,dtype=np.int16)
    for r in roots:
        assert typ[r]<0
        q=[r]; typ[r]=r; ts[r]=ids
        for i in q:
            ti[i,ts[i]]=ids
            for p in ps:
                j=p[i]
                if typ[j]<0:
                    typ[j]=r; ts[j]=p[ts[i]]; q.append(j)
    assert np.all(typ>=0)
    return ts,ti,typ
T,Ti,_=trans(ru,[0])
V,Vi,typ=trans(H,[0,1,1756])
if A is None: A=(typ[Ti]==1)
assert A.shape==(n,n) and np.array_equal(A,A.T) and np.all(A.sum(axis=1)==1755)
print("Building the two ordered-pair stabilizers.",flush=True)

# For each pair stabilizer keep inverse permutations, but only base images
# of the forward permutations. The base is faithful by the octagon BSGS.
K={}
for r in (1,1756):
    js=np.flatnonzero(typ==r)
    m=35942400//len(js)
    el=np.empty((m,n),dtype=np.int16); el[0]=ids
    eb=np.empty((m,len(base)),dtype=np.int16); eb[0]=ids[base]
    count=1; seen={eb[0].tobytes()}; gs=[]
    while count<m:
        i=int(rng.choice(js)); p=H[int(rng.integers(len(H)))]
        g=Vi[p[i]][p[V[i]]]
        if g[base].tobytes() in seen: continue
        assert g[0]==0 and g[r]==r
        gs.append(g)
        j=0
        while j<count:
            for g in gs:
                b=g[eb[j]]; key=b.tobytes()
                if key not in seen:
                    assert count<m
                    seen.add(key); eb[count]=b; el[count]=g[el[j]]
                    count+=1
            j+=1
    # Invert in batches in place to limit peak memory.
    for l in range(0,m,256):
        a=el[l:l+256]; ix=np.arange(len(a))[:,None]
        u=np.empty_like(a); u[ix,a]=ids
        a[:]=u
    K[r]=(el,eb)
    print("Pair",r,"order",m,"generators",len(gs),flush=True)

def rooted(y):
    # g_i = T_i V_j sends (0,typ[j]) to (i,y(i)).
    j=Ti[ids,y]
    v=T[np.arange(n)[:,None],V[j[:,None],base]]
    b=Vi[j[:,None],Ti[np.arange(n)[:,None],y[v]]]
    return j,np.ascontiguousarray(b)
cache={}
xs=[ids.copy()]; cents=[N]; chars=[(783,3276)]; words=["1"]
mass=1
def classify(y,word=None):
    global mass
    if np.array_equal(y,ids): return 0
    j,bs=rooted(y)
    for b in bs:
        c=cache.get(b.tobytes())
        if c is not None: return c
    assert word is not None
    i=int(np.flatnonzero(j!=0)[0]); r=int(typ[j[i]])
    g=T[i][V[j[i]]]; x=inv(g)[y[g]]
    assert x[0]==r
    ki,eb=K[r]
    ob={b.tobytes() for b in ki[np.arange(len(ki))[:,None],x[eb]]}
    cnt=sum(b.tobytes() in ob for b in bs)
    assert len(ki)%len(ob)==0
    cen=cnt*(len(ki)//len(ob))
    assert cen>0 and N%cen==0
    c=len(xs)
    cache.update(dict.fromkeys(ob,c))
    xs.append(y.copy()); cents.append(cen); words.append(word)
    f=int(np.count_nonzero(y==ids)); tr=int(A[ids,y].sum())
    a,rem=divmod(1755+15*(f-1)-tr,80)
    assert rem==0
    chars.append((a,f-1-a))
    mass+=N//cen
    assert mass<=N
    return c

letters=list(ru)+[inv(p) for p in ru]
draws=0
while mass<N:
    w=rng.integers(10,size=35)
    x=ids
    for j in w: x=letters[j][x]
    draws+=1
    old=len(xs)
    c=classify(x,"".join(map(str,w)))
    if len(xs)>old:
        z=x[x]; a=2
        while not np.array_equal(z,ids):
            classify(z,f"({c})^{a}")
            z=x[z]; a+=1
            assert a<100
    if draws in (50,200,1000,3000):
        print("draws",draws,"classes",len(xs),"missing mass",N-mass,flush=True)
    assert draws<10000
print("Complete Ru class census:",len(xs),"classes in",draws,"draws",flush=True)
print("Rows are (id, centralizer order, chi783, chi3276, power map from exponent 0, word).")
for c,x in enumerate(xs):
    p=[0]; z=x
    while not np.array_equal(z,ids):
        p.append(classify(z)); z=x[z]
    print(c,cents[c],*chars[c],p,words[c],flush=True)
```
