```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import numpy as np
import time, zlib, base64, json

clock=time.monotonic()
pc=np.array([i.bit_count() for i in range(16)],np.uint8)

def edge(a,b): return min(a,b),max(a,b)

@lru_cache(None)
def disks(k,t):
    if k==2: return ((),) if not t else ()
    out=[]
    for j in range(1,k-1):
        split=([(0,j)] if j>1 else [])+([(j,k-1)] if j<k-2 else [])
        for s in range(t+1):
            A=tuple(range(j+1))+tuple(range(k,k+s))
            B=tuple(range(j,k))+tuple(range(k+s,k+t))
            for a in disks(j+1,s):
                ea=[edge(A[x],A[y]) for x,y in a]
                for b in disks(k-j,t-s):
                    out.append(tuple(sorted(split+ea+[edge(B[x],B[y]) for x,y in b])))
    if t:
        for d in disks(k+1,t-1):
            if (0,k-1) not in d:
                out.append(tuple(sorted(d+((0,k),(k-1,k)))))
    return tuple(out)

@lru_cache(None)
def words(k):
    if k==1:return ((0,),)
    return tuple(w+(c,) for w in words(k-1) for c in range(min(4,max(w)+2)))

@lru_cache(None)
def profiles(k):
    result=[]
    for w in words(k):
        bw=np.zeros(1<<k,np.uint8)
        for i in range(1,1<<k):
            b=i&-i; bw[i]=bw[i^b]|1<<w[b.bit_length()-1]
        sizes=[]; look=[]; factors=[]; width=1
        for j in range(k):
            rim=(1<<w[j-1])|(1<<w[(j+1)%k])
            vals=[rim]+([rim|1<<c for c in range(4) if not rim>>c&1] if rim.bit_count()==1 else [])+[15]
            lookup=np.zeros(16,np.int32)
            for s in range(16):
                m=s|rim; lookup[s]=vals.index(15 if m.bit_count()>=3 else m)
            look.append(lookup); factors.append(width); width*=len(vals); sizes.append(len(vals))
        result.append((bw,sizes,look,factors,width))
    return result

def signatures(k,t,ds):
    # For every boundary word, store the DOWNWARD closure of its jointly
    # achievable corner masks. At a corner, any mask of size >=3 is top:
    # further outside colors can never make that star fail.
    e=4**t
    tail=(np.arange(e,dtype=np.int32)[None,:]>>(2*np.arange(t)[:,None]))&3
    inner=np.zeros((1<<t,e),np.uint8)
    for m in range(1,1<<t):
        b=m&-m; inner[m]=inner[m^b]|(1<<tail[b.bit_length()-1])
    opts=profiles(k)
    total_bytes=sum((p[-1]+7)//8 for p in opts)
    data=np.zeros((len(ds),total_bytes),np.uint8)
    a=np.zeros((len(ds),k+t),np.int32)
    chord=[]; hit=[]
    rimedges=[(i,(i+1)%k) for i in range(k)]
    for ix,d in enumerate(ds):
        ch=active=0
        for i,j in d:
            if j<k: ch|=1<<(k*i+j)
            if i<k: active|=1<<i
            if j<k: active|=1<<j
        for i,j in list(d)+rimedges:
            a[ix,i]|=1<<j; a[ix,j]|=1<<i
        chord.append(ch); hit.append(active)
    A=a&((1<<k)-1); B=a>>k
    block=max(1,min(128,100000//e))
    off=0
    for bw,sizes,look,factors,D in opts:
        ln=(D+7)//8
        for start in range(0,len(ds),block):
            sl=slice(start,min(len(ds),start+block)); m=A[sl].shape[0]
            bc=bw[A[sl]]
            passed=np.ones((m,e),bool)
            for j in range(k,k+t):
                passed &= pc[bc[:,j,None]|inner[B[sl,j]]]>=3
            code=np.zeros((m,e),np.int32)
            for j in range(k):
                code+=factors[j]*look[j][bc[:,j,None]|inner[B[sl,j]]]
            code[~passed]=D
            reach=np.zeros((m,D+1),bool)
            reach[np.arange(m)[:,None],code]=True
            grid=reach[:,:D].reshape((m,)+tuple(reversed(sizes)))
            for j,s in enumerate(sizes):
                q=np.moveaxis(grid,k-j,-1)
                q[...,:-1] |= q[...,-1:]
                if s>2:q[...,0] |= np.any(q[...,1:-1],axis=-1)
            data[sl,off:off+ln]=np.packbits(grid.reshape(m,D),axis=1,bitorder="little")
        off+=ln
    return [(ch,hi,int.from_bytes(row.tobytes(),"little"),t,d)
            for ch,hi,row,d in zip(chord,hit,data,ds)]

def dominates(r,s):
    # Replacing target s by the harder r is safe in ANY legal placement:
    # r uses only chords already in s, and r activates every degree-two
    # corner activated by s. Passing masks can only grow on going r -> s.
    return r[0]&s[0]==r[0] and r[1]&s[1]==s[1] and r[2]&s[2]==r[2]

frontiers={}
for k,max_t in ((4,5),(5,3),(6,2)):
    frontier=[]
    for t in range(max_t+1):
        ds=disks(k,t)
        rows=signatures(k,t,ds)
        for r in rows:
            if any(dominates(s,r) for s in frontier):continue
            frontier=[s for s in frontier if not dominates(r,s)]
            frontier.append(r)
        assert all(any(dominates(s,r) for s in frontier) for r in rows)
        print("rim",k,"t",t,"fillings",len(ds),"cumulative frontier",len(frontier),
              "representatives by order",sorted(Counter(s[3] for s in frontier).items()),
              "elapsed",round(time.monotonic()-clock,2),flush=True)
    frontiers[k]=frontier
    if k==4:
        print("quadrilateral frontier (t, extra edges in root-peeling labels):",
              [(r[3],r[4]) for r in frontier],flush=True)

# Exact joint-table reduction on the hardest four-hole pure-wheel control.
# A successful assignment for a representative tuple proves existence for
# every legally dominated target tuple, even if different faces share stars.
from pysat.solvers import Solver
core_faces=((0,1,7,8),(2,5,4,6),(2,5,9),(2,6,9),(3,4,5),
            (3,4,10,7),(4,6,10),(5,7,6,9),(6,7,10))
outer=(0,1,7,3,5,7,8)
n=11
rimedges=lambda f:{edge(f[j-1],v) for j,v in enumerate(f)}
base=set.union(*(rimedges(f) for f in (outer,)+core_faces))
holes=[f for f in core_faces if len(f)>3]
assert all(len(f)==4 for f in holes)
def instantiate(f,d):
    return {edge(f[a],f[b]) for a,b in d if b<len(f)}

# Count original cap tuples by disjoint chord sets, without expansion.
groups=[]
for f in holes:
    H=Counter()
    for t in range(6):
        for d in disks(4,t):
            ch=frozenset(instantiate(f,d))
            if not ch&base: H[t,ch]+=1
    groups.append(H)
dp={(0,frozenset()):1}
for H in groups:
    D=Counter()
    for (t,c),num in H.items():
        for (u,p),mult in dp.items():
            if not c&p: D[t+u,c|p]+=num*mult
    dp=D
by_order=Counter()
for (t,c),num in dp.items(): by_order[n+t]+=num

def verify(extra):
    nb=[set() for _ in range(max(max(x) for x in base|extra)+1)]
    for a,b in base|extra:nb[a].add(b);nb[b].add(a)
    with Solver(name='g3') as S:
        X=lambda v,c:4*v+c+1
        for v,ns in enumerate(nb):
            S.add_clause([X(v,c) for c in range(4)])
            for a,b in combinations(range(4),2): S.add_clause([-X(v,a),-X(v,b)])
            for forb in combinations(range(4),min(3,len(ns))-1):
                S.add_clause([X(u,c) for u in ns for c in range(4) if c not in forb])
        if not S.solve():return None
        mod=set(S.get_model())
        w=tuple(next(c for c in range(4) if X(v,c) in mod) for v in range(len(nb)))
        assert all(len({w[u] for u in ns})>=min(3,len(ns)) for ns in nb)
        return w

# Use a single selector SAT formula for the local caps instead of rebuilding
# a SAT solver for every product tuple. Give each cap its own internal slots;
# conditional neighborhood clauses use presence-of-color variables.
def joint_solver():
    from pysat.formula import IDPool
    pool=IDPool()
    X=lambda v,c:pool.id(('x',v,c))
    S=Solver(name="g3")
    def add_color(v):
        S.add_clause([X(v,c) for c in range(4)])
        for a,b in combinations(range(4),2):S.add_clause([-X(v,a),-X(v,b)])
    for v in range(n):add_color(v)
    orig=[{b if a==v else a for a,b in base if v in (a,b)} for v in range(n)]
    extras=[[] for _ in range(n)]; active=[[] for _ in range(n)]; options=[]
    for h,f in enumerate(holes):
        opts=[]
        for r in frontiers[4]:
            _,_,_,t,d=r; ch=instantiate(f,d)
            if ch&base: continue
            j=len(opts); switch=pool.id(('select',h,j))
            lab=f+tuple((h,j,i) for i in range(t)); nb=[set() for _ in lab]
            for a,b in d:nb[a].add(lab[b]);nb[b].add(lab[a])
            for i in range(4,4+t):
                v=lab[i];add_color(v)
                for forb in combinations(range(4),2):
                    S.add_clause([-switch]+[X(u,c) for u in nb[i] for c in range(4) if c not in forb])
            for i,v in enumerate(f):
                if not nb[i]:continue
                active[v].append(switch)
                for c in range(4):
                    p=pool.id(('contribution',h,j,i,c))
                    S.add_clause([-p,switch]);S.add_clause([-p]+[X(u,c) for u in nb[i]])
                    extras[v].append((c,p))
            opts.append((switch,ch,t,d))
        switches=[s for s,_,_,_ in opts]
        S.add_clause(switches)
        # Linear at-most-one encoding.
        from pysat.card import CardEnc,EncType
        if len(switches)>1:S.append_formula(CardEnc.atmost(switches,bound=1,vpool=pool,encoding=EncType.seqcounter).clauses)
        options.append(opts)
    for v,ns in enumerate(orig):
        for d in range(2,4):
            if len(ns)<d-1: continue
            for forbidden in combinations(range(4),d-1):
                a=[X(u,c) for u in ns for c in range(4) if c not in forbidden]
                a.extend(p for c,p in extras[v] if c not in forbidden)
                if len(ns)>=d:S.add_clause(a)
                else:
                    for s in active[v]:S.add_clause([-s]+a)
    return S,options

S,options=joint_solver()
counts=Counter()
def scan(h,used,pick):
    if h<len(options):
        for opt in options[h]:
            if not opt[1]&used:scan(h+1,used|opt[1],pick+(opt,))
        return
    counts["representative tuples"]+=1
    if not S.solve(assumptions=[p[0] for p in pick]):
        extra=set();start=n
        for f,(_,_,t,d) in zip(holes,pick):
            lab=f+tuple(range(start,start+t));start+=t
            extra.update(edge(lab[a],lab[b]) for a,b in d)
        assert verify(extra) is None
        print("ZERO independent one-hot unrestricted count 0, outer",outer,
              "base faces",core_faces,"extra edges",sorted(extra),flush=True)
        raise SystemExit
    if counts["representative tuples"]%5000==0 and time.monotonic()-clock>249:
        print("PARTIAL representatives",counts,"no zero yet; options",list(map(len,options)),
              "entire target space by assembled order",sorted(by_order.items()),flush=True)
        raise SystemExit
scan(0,set(),())
S.delete()
print("four-hole layout",core_faces,"outer",outer,"options per hole",list(map(len,options)),
      "all representatives pass",dict(counts),"legal target tuples",sum(by_order.values()),
      "by assembled order",sorted(by_order.items()),"elapsed",round(time.monotonic()-clock,2))
```
