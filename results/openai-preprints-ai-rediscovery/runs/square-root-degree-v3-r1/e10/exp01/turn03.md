```python
from pathlib import Path
from itertools import combinations
from functools import lru_cache
from collections import Counter
import math, json, hashlib, warnings, time
import numpy as np
from scipy.optimize import linprog, OptimizeWarning

start=time.monotonic()
root=Path("/tmp/seven-walsh-chambers-zzcv0m9v")
root.mkdir(exist_ok=True)
keys=root/"keys.json"
if keys.exists():
    rows=[(int(k,16),ms) for k,ms in json.loads(keys.read_text())]
elif (root/"chambers.jsonl").exists():
    rows=[(int(k,16),ms) for k,_,_,ms,_ in map(json.loads,(root/"chambers.jsonl").open())]
else:
    warnings.filterwarnings("ignore",category=OptimizeWarning)
    V=np.array([[(s>>i).bit_count() for i in range(7)] for s in range(128)])
    dn=[sum(1<<int(t) for t in np.flatnonzero(np.all(V<=v,axis=1))) for v in V]
    up=[sum(1<<t for t in range(128) if dn[t]>>s&1) for s in range(128)]
    def walk(pool,k=0,ms=()):
        yield k,ms
        while pool:
            b=pool&-pool;s=b.bit_length()-1;pool^=b
            yield from walk(pool&~up[s],k|dn[s],ms+(s,))
    rows=[]
    for k,ms in walk((1<<128)-1):
        if not k: continue
        mi=[s for s in range(128) if not k>>s&1 and not (dn[s]^(1<<s))&~k]
        if mi:
            H=(V[mi,None,:]-V[np.array(ms)[None,:],:]).reshape(-1,7)
            if not linprog(np.ones(7),A_ub=-H,b_ub=-np.ones(len(H)),method="highs-ds",options={"threads":1}).success: continue
        rows.append((k,ms))
assert hashlib.sha256(b"".join(k.to_bytes(16,"little") for k,_ in rows)).hexdigest()=="cec9f60d8a13e649e1b03eb7e472f352e2df461fa4360dea06918c7af4421f1f"
if not keys.exists(): keys.write_text(json.dumps([(hex(k),ms) for k,ms in rows]))

# Exact conditional Boolean oracle on four input coordinates. Restricting the
# other coordinates leaves Walsh support inside J = K intersect 2^H because
# K is a downset. Keep the mean as well as the four first coefficients.
Z=np.array([[(-1)**((s&x).bit_count()) for s in range(16)] for x in range(16)],dtype=np.int32)
F=1-2*((np.arange(65536,dtype=np.int32)[:,None]>>np.arange(16))&1)
W=(F@Z).astype(np.int32)
supp=(W!=0)@(1<<np.arange(16,dtype=np.int32))
chow=np.abs(W[:,[0,1,2,4,8]])
del F,W

# Compress H to a proper subset T. An omitted first coefficient is charged
# to the nearest retained coordinate on its right (the weights are sorted).
# For every legal local table certify that the vector (mean, charged singles)
# belongs to the unrestricted bounded-table Chow zonotope on T. This allows
# arbitrary external bias, not just centered functions.
def det(M):
    if not M: return 1
    return sum((-1)**j*v*det([r[:j]+r[j+1:] for r in M[1:]]) for j,v in enumerate(M[0]))
@lru_cache(None)
def facets(t):
    xs=[[1]+[1-2*((x>>i)&1) for i in range(t)] for x in range(1<<t)]
    normals=set()
    for B in combinations(xs,t):
        u=tuple(abs(det([r[:j]+r[j+1:] for r in B])) for j in range(t+1))
        g=math.gcd(*u)
        if g: normals.add(tuple(z//g for z in u))
    # Sign symmetry lets us use the positive orthant of normals and points.
    A=np.array(sorted(normals),dtype=np.int32)
    b=np.abs(np.array(xs,dtype=np.int32)@A.T).sum(axis=0)*(16//(1<<t))
    return A,b

@lru_cache(None)
def compress(J):
    pts=np.unique(chow[(supp & (65535^J))==0],axis=0)
    good=[]
    for T in range(8,15):
        inds=[i for i in range(4) if T>>i&1]
        A,cap=facets(len(inds))
        P=np.column_stack([pts[:,0]]+[pts[:,prev+2:i+2].sum(axis=1)
                   for prev,i in zip([-1]+inds,inds)])
        if np.all(P@A.T<=cap): good.append(T)
    return tuple(good)

# Exact unconditional box bound for a surviving coordinate set S against
# a single maximal cost mask M. For each threshold Chow vector pool adjacent
# ratios on the nondecreasing-weight cone, with zero-cost gaps moved right.
cuts={}
for a in range(1,8):
    N=1<<a; full=(1<<N)-1
    arr={k&full for k,_ in rows if (k&full).bit_count()==N//2}
    cuts[a]=sorted({tuple(sum(1-2*((s>>i)&1) for s in range(N) if k>>s&1) for i in range(a))
                for k in arr if all(((k>>s)^(k>>(N-1-s)))&1 for s in range(N//2))})
@lru_cache(None)
def safe(S,M):
    inds=[i for i in range(7) if S>>i&1]; a=len(inds)
    if a==0: return True
    if max(inds)>=M.bit_length(): return False
    if all((S>>i).bit_count()<=(M>>i).bit_count() for i in range(7)): return True
    L=420
    for vec in cuts[a]:
        v=[0]*7
        for i,b in zip(inds,vec): v[i]=b
        stack=[];h=0
        for i,wi in enumerate(v):
            h+=wi
            if not M>>i&1: continue
            q=1
            while stack and stack[-1][0]*q>h*stack[-1][1]:
                z,p=stack.pop();h+=z;q+=p
            stack.append((h,q));h=0
        if h or sum(z*z*(L//p) for z,p in stack)>(1<<(2*a-2))*L: return False
    return True

def embed(H,s):
    return sum(1<<i for j,i in enumerate(H) if s>>j&1)
maps={a:[(sum(1<<i for i in H),[embed(H,s) for s in range(16)])
         for H in combinations(range(a),4)] for a in range(4,8)}
cnt=Counter();new=Counter();grouphits=Counter();certs=[]
prev=root/"unconditional-residual.json"
res={int(k,16) for k,_,_ in json.loads(prev.read_text())} if prev.exists() else None
for K,ms in rows:
    a=sum(K>>(1<<i)&1 for i in range(7))
    if a<4:continue
    U=(1<<a)-1
    if any(safe(U,M) for M in ms):
        cnt["one universal mask"]+=1
        continue
    found=False
    for H,E in maps[a]:
        J=sum(((K>>s)&1)<<i for i,s in enumerate(E))
        for T in compress(J):
            S=(U^H)|E[T]
            M=next((M for M in ms if safe(S,M)),None)
            if M is not None:
                certs.append((hex(K),H,J,T,S,M))
                cnt["conditional four-bit compression"]+=1
                grouphits[H.bit_count()-T.bit_count()]+=1
                if res is None or K in res: new[a,max(s.bit_count() for s in ms)]+=1
                found=True
                break
        if found: break
    if not found: cnt["not certified here"]+=1
(root/"slice-compression.json").write_text(json.dumps(certs))
print("arity >= 4:",dict(cnt))
print("certificates not already covered by turn 2" if res is not None else "compression certificates by (arity,degree)",sorted(new.items()))
print("number of input slots removed:",dict(grouphits))
print("four-variable ideals queried:",compress.cache_info().currsize,"seconds:",round(time.monotonic()-start,1))
print("certificate SHA256:",hashlib.sha256(json.dumps(certs).encode()).hexdigest())
```
