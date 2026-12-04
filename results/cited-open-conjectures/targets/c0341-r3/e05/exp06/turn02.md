```python
import itertools, pickle
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
import numpy as np
from pysat.solvers import Solver

with open("/tmp/sharp_c12_9aky_tag.pkl","rb") as f:
    masks, pm, card, disks = pickle.load(f)
n = 12
tw = [tuple((h+e*i)%n for i in range(n)) for e in (1,-1) for h in range(n)]
def pack(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

# Exact mixed-short-odd-walk test. Pad a triangle to length 5.
# A mixed closed walk of length 5 has either two or four cyclic monochromatic runs.
def walks(E,N):
    g = np.zeros((N,N),bool)
    for i,j in E:
        g[i,j]=g[j,i]=True
    p=g
    out=[]
    for t in range(4):
        out.append(p[:n,:n].copy())
        p=p@g
    return np.array(out)

@lru_cache(None)
def geometry(buf,right):
    z=np.frombuffer(buf,np.bool_).reshape(4,n,n)
    x,y=z[0],z[1]
    aa=x[:,:,None,None] & x[None,None,:,:]
    ab=(x[:,:,None,None] & y[None,None,:,:]) | (y[:,:,None,None] & x[None,None,:,:])
    if right:
        return tuple(pack(a) for a in z[::-1])+(pack(ab.transpose(3,0,1,2)),pack(aa.transpose(3,0,1,2)))
    return tuple(pack(a) for a in z)+(pack(aa),pack(ab))

# Enumerate all (5:2) seam laws, quotienting by S5 but not by rim symmetries.
colors=[i for i in range(32) if i.bit_count()==2]
tr=defaultdict(list)
for perm in itertools.permutations(range(5)):
    row=bytes(sum(1<<perm[j] for j in range(5) if x>>j&1) for x in range(32))+bytes(224)
    for a in colors:
        for b in colors:
            if row[a]==3 and row[b]==12:
                tr[a,b].append(row)
def canonical(w):
    return min(w.translate(p) for p in tr[w[0],w[1]])
def words(w):
    if len(w)==n:
        if not w[-1]&w[0]:
            yield canonical(w)
    else:
        for b in colors:
            if not b&w[-1]:
                yield from words(w+bytes([b]))
W=sorted(set(words(bytes([3,12]))))
wi={w:i for i,w in enumerate(W)}
arr=np.frombuffer(b''.join(W),np.uint8).reshape(-1,n)
pull=[]
for p in tw:
    inv=np.argsort(p)
    pull.append([wi[canonical(bytes(w[i] for i in inv))] for w in W])
pull=np.array(pull)
print("labeled C12 integral seam laws modulo palette permutations:",len(W),flush=True)

# Exact reductions relative to fixed rim sets. A private path of length >=4
# extends between any two Petersen vertices; a dominated vertex copies its witness.
def reduce(E,N):
    a={i:set() for i in range(N)}
    for i,j in E:
        a[i].add(j); a[j].add(i)
    def erase(v):
        for u in a.pop(v):
            a[u].remove(v)
    while True:
        v=next((v for v in a if v>=n and (len(a[v])<=1 or any(v!=u and a[v]<=a[u] for u in a))),None)
        if v is not None:
            erase(v); continue
        path=None
        for v in a:
            if v>=n and len(a[v])==2:
                continue
            for b in a[v]:
                q=[]
                t,s=v,b
                while s>=n and len(a[s])==2:
                    q.append(s)
                    t,s=s,next(iter(a[s]-{t}))
                if len(q)>=3:
                    path=q; break
            if path:
                break
        if not path:
            break
        for v in path:
            erase(v)
    ids={v:j for j,v in enumerate(sorted(a))}
    return tuple(sorted((ids[v],ids[u]) for v in a for u in a[v] if v<u)),len(a)

kg = np.zeros((32,32),bool)
for a in colors:
    for b in colors:
        kg[a,b]=not (a&b)
kp=[kg,kg@kg,kg@kg@kg]
assert (kp[-1]@kg)[np.ix_(colors,colors)].all()
stats=Counter()
@lru_cache(None)
def laws(E,N):
    z=walks(E,N)
    ok=np.ones(len(W),bool)
    for t in range(3):
        for a,b in zip(*np.where(np.triu(z[t],1))):
            ok &= kp[t][arr[:,a],arr[:,b]]
    if N>n and ok.any():
        X=lambda v,c:5*v+c+1
        clauses=[]
        for v in range(N):
            for c in range(5):
                clauses.append([X(v,j) for j in range(5) if j!=c])
            for ijk in itertools.combinations(range(5),3):
                clauses.append([-X(v,j) for j in ijk])
        for a,b in E:
            for c in range(5):
                clauses.append([-X(a,c),-X(b,c)])
        with Solver(name="g3",bootstrap_with=clauses) as sat:
            for j in np.flatnonzero(ok):
                stats['precolored SAT queries']+=1
                ok[j]=sat.solve(assumptions=[X(v,c) for v,b in enumerate(W[j]) for c in range(5) if b>>c&1])
    return ok

left=[]; right=[]; cL=[]; cR=[]; sizes=[]
for d,hist,e,labels,E,f in disks:
    N=len(labels)
    z=walks(E,N)
    left.append(geometry(z.tobytes(),False))
    right.append([geometry(z[:,p,:][:,:,p].tobytes(),True) for p in tw])
    er,nr=reduce(E,N)
    good=laws(er,nr)
    sizes.append(int(good.sum()))
    cL.append(pack(good))
    cR.append([pack(row) for row in good[pull]])
print("disk law counts (min,max), reduced CSPs, SAT queries:",min(sizes),max(sizes),laws.cache_info().currsize,dict(stats),flush=True)

H=Counter(); misses=Counter(); missed=[]; best=(Fraction(0),None)
tabs=np.array([v[-1] for v in disks])
for i,di in enumerate(disks):
    Avals=(di[-1]+tabs[i:,pm]-card).max(axis=-1)
    for j in range(i,len(disks)):
        dj=disks[j]
        for t in range(24):
            if any(a&b for a,b in zip(left[i],right[j][t])):
                continue
            A=int(Avals[j-i,t]); D=di[0]+dj[0]
            H[A-2*D]+=1
            r=Fraction(5*D-8,A)
            if r>best[0]:
                best=(r,(i,j,t,5*D-8,A))
            if not cL[i]&cR[j][t]:
                misses[di[0],dj[0]]+=1
                missed.append((i,j,t))
print("eligible unordered disk pairs x labeled twists:",sum(H.values()),"offset histogram:",sorted(H.items()))
print("best eligible unit W/A:",best)
print("eligible gluings without shared integral law:",len(missed),dict(misses),"first:",missed[:8])
if missed:
    import tempfile
    with tempfile.NamedTemporaryFile(prefix="sharp_c12_misses_",suffix=".pkl",delete=False) as out:
        pickle.dump(missed,out)
        print(out.name)
```
