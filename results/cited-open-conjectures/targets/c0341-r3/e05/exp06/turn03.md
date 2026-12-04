```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from itertools import permutations, combinations
import random
import numpy as np
from pysat.solvers import Solver

def rotation(F):
    return {(v,f[i-1]):f[(i+1)%len(f)] for f in F for i,v in enumerate(f)}

def mapkey(F):
    r=rotation(F); rev={(v,w):u for (v,u),w in r.items()}
    nb=defaultdict(list)
    for v,u in r: nb[v].append(u)
    sig={v:(len(ns),tuple(sorted(len(nb[u]) for u in ns))) for v,ns in nb.items()}
    groups=defaultdict(list)
    for v,u in r: groups[sig[v],sig[u]].append((v,u))
    best=None
    for v,u in groups[min(groups,key=lambda x:(len(groups[x]),x))]:
        for rot in (r,rev):
            ids={v:0}; order=[(v,u)]; code=bytearray()
            for a,start in order:
                b=start; code.append(len(nb[a]))
                while True:
                    if b not in ids:
                        ids[b]=len(ids); order.append((b,a))
                    code.append(ids[b]); b=rot[a,b]
                    if b==start: break
            c=bytes(code)
            if best is None or c<best: best=c
    return best

def children(F,M):
    deg=Counter(v for f in F for v in f); z=max(deg)+1
    ins=tuple(range(z+1,z+M))
    for j,f in enumerate(F):
        for i,y in enumerate(f):
            if deg[y]!=2: continue
            u,v=f[i-1],f[(i+1)%len(f)]
            yield (u,y,v), F[:j]+(f[:i]+(z,)+f[i+1:],)+F[j+1:]+((u,y)+ins+(z,), (y,v,z)+ins[::-1])

def openings(F,L):
    loc={(v,f[(i+1)%len(f)]):(j,i) for j,f in enumerate(F) for i,v in enumerate(f)}
    for (u,v),(j,i) in loc.items():
        h,t=loc[v,u]; f,g=F[j],F[h]
        if u>=v or j==h or len(f)!=L or len(g)!=L or len(set(f)&set(g))!=2: continue
        a,b=f[i:]+f[:i],g[t:]+g[:t]
        rim=(v,)+a[2:]+(u,)+b[2:]
        yield (u,v),rim,tuple(ff for l,ff in enumerate(F) if l not in (j,h))+(rim,)

n=12
masks=[s for s in range(1<<n) if not s&((s<<1)|(s>>(n-1)))]
mi={s:i for i,s in enumerate(masks)}
card=np.array([s.bit_count() for s in masks],dtype=np.int16)
tw=[tuple((h+e*i)%n for i in range(n)) for e in (1,-1) for h in range(n)]
pm=np.array([[mi[sum(1<<p[j] for j in range(n) if s>>j&1)] for s in masks] for p in tw])

def trace(E,N):
    g=[0]*N
    for a,b in E: g[a]|=1<<b; g[b]|=1<<a
    @lru_cache(None)
    def alpha(p):
        if not p: return 0
        b=p&-p; q=p^b; a=g[b.bit_length()-1]
        if not q&a: return 1+alpha(q)
        return max(alpha(q),1+alpha(q&~a))
    ans=[]
    for s in masks:
        t=s; x=0
        while t:
            b=t&-t; x|=g[b.bit_length()-1]; t^=b
        ans.append(-1000 if s&x else s.bit_count()+alpha(((1<<N)-(1<<n))&~x))
    return np.array(ans,dtype=np.int16)

base=tuple(range(7)); parents=[((),(base,base[::-1]))]; disks=[]
for d in range(2,6):
    seen=set(); nxt=[]
    for hist,F in parents:
        for step,G in children(F,5):
            key=mapkey(G)
            if key not in seen:
                seen.add(key); nxt.append((hist+(step,),G))
    parents=nxt; seen=set()
    for hist,F in parents:
        for e,rim,D in openings(F,7):
            key=mapkey(D)
            if key in seen: continue
            seen.add(key)
            N=5*d+2; labels=rim+tuple(sorted(set(range(N))-set(rim)))
            ren={v:i for i,v in enumerate(labels)}
            E=tuple(sorted((ren[u],ren[v]) for u,v in rotation(D) if ren[u]<ren[v]))
            disks.append((d,hist,e,rim,E,trace(E,N)))
assert len(disks)==155

def pack(a): return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
def walks(E,N):
    g=np.zeros((N,N),bool)
    for i,j in E: g[i,j]=g[j,i]=True
    p=g; out=[]
    for _ in range(4): out.append(p[:n,:n].copy()); p=p@g
    return np.array(out)

@lru_cache(None)
def geom(buf,right):
    z=np.frombuffer(buf,np.bool_).reshape(4,n,n); x,y=z[:2]
    aa=x[:,:,None,None]&x[None,None,:,:]
    ab=(x[:,:,None,None]&y[None,None,:,:])|(y[:,:,None,None]&x[None,None,:,:])
    if right: return tuple(pack(a) for a in z[::-1])+(pack(ab.transpose(3,0,1,2)),pack(aa.transpose(3,0,1,2)))
    return tuple(pack(a) for a in z)+(pack(aa),pack(ab))

# A short odd cycle exists iff there is a length-5 closed walk. A mixed
# walk of that length has either two or four cyclic runs on the two disks.
left=[]; right=[]
for d,_,_,_,E,_ in disks:
    z=walks(E,5*d+2)
    left.append(geom(z.tobytes(),False))
    right.append([geom(z[:,p,:][:,:,p].tobytes(),True) for p in tw])
H=Counter(); best=(Fraction(0),None); todo=[]
tabs=np.array([D[-1] for D in disks])
for i,di in enumerate(disks):
    vals=(di[-1]+tabs[i:,pm]-card).max(axis=-1)
    for j in range(i,len(disks)):
        for t in range(24):
            if any(a&b for a,b in zip(left[i],right[j][t])): continue
            A=int(vals[j-i,t]); D=di[0]+disks[j][0]; wt=5*D-8
            H[A-2*D]+=1; todo.append((i,j,t))
            if Fraction(wt,A)>best[0]: best=Fraction(wt,A),(i,j,t,wt,A)
print("eligible pairs/twists",len(todo),"offset histogram",sorted(H.items()),"best",best,flush=True)
i,j,t,_,_=best[1]
print("best reconstruction: steps,deleted edge,rim on each side; first rim index i maps to h+e*i on second:",
      disks[i][1:4],disks[j][1:4],(t%12,1 if t<12 else -1),flush=True)

def reduce(E,N):
    a={i:set() for i in range(N)}
    for i,j in E: a[i].add(j); a[j].add(i)
    def erase(v):
        for u in a.pop(v): a[u].remove(v)
    while True:
        v=next((v for v in a if v>=n and (len(a[v])<=1 or any(v!=u and a[v]<=a[u] for u in a))),None)
        if v is not None: erase(v); continue
        path=None
        for v in a:
            if v>=n and len(a[v])==2: continue
            for b in a[v]:
                q=[]; t,s=v,b
                while s>=n and len(a[s])==2:
                    q.append(s); t,s=s,next(iter(a[s]-{t}))
                if len(q)>=3: path=q; break
            if path: break
        if not path: break
        for v in path: erase(v)
    ids={v:j for j,v in enumerate(sorted(a))}
    return tuple(sorted((ids[v],ids[u]) for v in a for u in a[v] if v<u)),len(a)

cols=[s for s in range(32) if s.bit_count()==2]
tr=defaultdict(list)
for p in permutations(range(5)):
    row=bytes(sum(1<<p[j] for j in range(5) if x>>j&1) for x in range(32))+bytes(224)
    for a in cols:
        for b in cols:
            if row[a]==3 and row[b]==12: tr[a,b].append(row)
def canon(w): return min(w.translate(p) for p in tr[w[0],w[1]])
def words(w):
    if len(w)==n:
        if not w[-1]&w[0]: yield canon(w)
    else:
        for b in cols:
            if not b&w[-1]: yield from words(w+bytes([b]))
W=sorted(set(words(bytes([3,12])))); wi={w:i for i,w in enumerate(W)}
arr=np.frombuffer(b''.join(W),np.uint8).reshape(-1,n)
pull=np.array([[wi[canon(bytes(w[i] for i in np.argsort(p)))] for w in W] for p in tw])
kg=np.zeros((32,32),bool)
for a in cols:
    for b in cols: kg[a,b]=not(a&b)
kp=[kg,kg@kg,kg@kg@kg]
assert (kp[-1]@kg)[np.ix_(cols,cols)].all()
types={}; tids=[]
for d,_,_,_,E,_ in disks:
    key=reduce(E,5*d+2); tids.append(types.setdefault(key,len(types)))
rng=random.Random(437); remaining=set(range(len(W))); orbits=[]
while remaining:
    orb=sorted(set(map(int,pull[:,min(remaining)]))); remaining.difference_update(orb); orbits.append(orb)
rng.shuffle(orbits)
print("disk CSPs",len(types),"seam laws",len(W),"dihedral orbits",len(orbits),flush=True)

def setup(E,N):
    z=walks(E,N); allow=np.ones(len(W),bool)
    for t in range(3):
        for a,b in zip(*np.where(np.triu(z[t],1))):
            allow &= kp[t][arr[:,a],arr[:,b]]
    if N==n: return allow,None
    X=lambda v,c:5*v+c+1
    C=[]
    for v in range(N):
        for c in range(5): C.append([X(v,j) for j in range(5) if j!=c])
        for js in combinations(range(5),3): C.append([-X(v,j) for j in js])
    for a,b in E:
        for c in range(5): C.append([-X(a,c),-X(b,c)])
    return allow,Solver(name="g3",bootstrap_with=C)

systems=[setup(*key) for key in types]
asm=[[5*v+c+1 for v,b in enumerate(w) for c in range(5) if b>>c&1] for w in W]
good=np.zeros((len(types),len(W)),bool)
offset=0; calls=0
for end in sorted(set(min(len(orbits),v) for v in (4,16,64,len(orbits)))):
    batch=np.array([j for orb in orbits[offset:end] for j in orb])
    for q,(allow,sat) in enumerate(systems):
        js=batch[allow[batch]]
        if sat is None: good[q,js]=True
        else:
            for j in js: good[q,j]=sat.solve(assumptions=asm[j])
            calls+=len(js)
    offset=end
    L=[pack(x[batch]) for x in good]
    R=[[pack(row) for row in x[pull[:,batch]]] for x in good]
    memo={}
    def miss(i,j,t):
        key=(tids[i],tids[j],t)
        if key not in memo: memo[key]=not (L[key[0]]&R[key[1]][t])
        return memo[key]
    todo=[q for q in todo if miss(*q)]
    print("orbits tried",end,"SAT queries",calls,"eligible pairs still lacking shared (5:2) law",len(todo),flush=True)
    if not todo: break
if todo:
    print("remaining depths",Counter((disks[i][0],disks[j][0]) for i,j,t in todo))
    for i,j,t in todo[:8]: print("incompatible",disks[i][1:4],disks[j][1:4],t)
for _,sat in systems:
    if sat is not None: sat.delete()
```
