```python
import itertools as I
from collections import Counter
import numpy as np
from pysat.solvers import Solver

V = range(1,64)
ALL = (1<<63)-1
def bit(p): return 1<<(p-1)
def mask(ps): return sum(bit(p) for p in ps)
def pts(m):
    while m:
        b=m&-m
        yield b.bit_length()
        m^=b
def pair(p,q): return (((((p&21)<<1)|((p&42)>>1))&q).bit_count()&1)
N=[0]+[mask(q for q in V if pair(p,q)) for p in V]
def paths(first,last,S,A,k):
    if k==6:
        if first<last: yield S
        return
    for q in pts(A&N[last]):
        yield from paths(first,q,S|bit(q),A&~N[last]&~bit(q),k+1)
P=np.fromiter((f for v in V for f in paths(v,v,bit(v),ALL^bit(v),1)),np.uint64)
assert len(P)==725760

X=[18,19,22,23,26,27,30,31]; Y=[p^16 for p in X]
E=X+Y
emap={p:i for i,p in enumerate(E)}
choices=[(sum(1<<l for l in a+b),mask(E[l] for l in a+b))
         for a in I.combinations(range(8),4) for b in I.combinations(range(8,16),3)]
seeds=set()
for r in (1,4,5,8,9,12,13):
    base=mask([16,32,33,r])
    F=P[(P&np.uint64(ALL^(base|mask(E))))==0]&np.uint64(ALL^base)
    bad=np.zeros(65536,dtype=bool)
    for f in np.unique(F): bad[sum(1<<emap[p] for p in pts(int(f)))]=True
    for l in range(16):
        arr=bad.reshape(-1,2,1<<l)
        arr[:,1,:]|=arr[:,0,:]
    for code,ws in choices:
        if not bad[code] and ws&N[r]&mask(X) and ws&N[r]&mask(Y):
            seeds.add((r,base|ws))
assert len(seeds)==512
trans=[[0]+[p^(w if pair(p,w) else 0) for p in V] for w in range(1,16) if not pair(1,w)]
reps=[]
while seeds:
    rep=min(seeds); seeds.remove(rep); stack=[rep]; weight=0
    while stack:
        r,S=stack.pop(); weight+=1
        for t in trans:
            q=(t[r],mask(t[p] for p in pts(S)))
            if q in seeds: seeds.remove(q); stack.append(q)
    reps.append((*rep,weight))
assert len(reps)==23

def component(p,U,adj):
    seen=todo=bit(p)
    while todo:
        nbs=0
        for q in pts(todo): nbs|=adj[q]
        todo=nbs&U&~seen; seen|=todo
    return seen

def reduce_domain(S,U,table):
    f=table[(table&np.uint64(ALL^U))==0]&np.uint64(ALL^S)
    if np.any(f==0): return None
    tail=f&(f-np.uint64(1))
    singles=int(np.bitwise_or.reduce(f[tail==0],initial=np.uint64(0)))
    U&=~singles
    f=np.unique(f[(f&np.uint64(singles))==0])
    tail=f&(f-np.uint64(1))
    adj=N.copy()
    for h in f[(tail&(tail-np.uint64(1)))==0]:
        p,q=pts(int(h))
        adj[p]&=~bit(q); adj[q]&=~bit(p)
    U=component(next(pts(S)),U,adj)
    if S&~U: return None
    return U,f[(f&np.uint64(ALL^U))==0],adj

def game(S,U,adj,k):
    ps=list(pts(U)); cs=list(pts(S)); n=len(cs); m=len(ps)
    ids={p:i for i,p in enumerate(ps)}
    cl=[sum(1<<ids[q] for q in pts((adj[p]|bit(p))&U)) for p in ps]
    moves=[[j for j,q in enumerate(cs) if q==p or pair(p,q)] for p in cs]
    safe=np.array([((1<<m)-1)^cl[ids[p]] for p in cs],dtype=np.uint64)
    w=np.full((n,)*k,np.uint64((1<<m)-1))
    for axis in range(k):
        shape=[1]*k; shape[axis]=n; w&=safe.reshape(shape)
    rows=tuple(np.array(i) for i in zip(*I.combinations_with_replacement(range(n),k)))
    lut=np.zeros(((m+7)//8,256),dtype=np.uint64)
    for i,arr in enumerate(lut):
        for j in range(1,256):
            b=j&-j; t=8*i+b.bit_length()-1
            arr[j]=arr[j-b]|np.uint64(cl[t] if t<m else 0)
    hist=[]
    while True:
        rr=w[rows]
        hist.append((int(np.count_nonzero(rr)),sum(int(h).bit_count() for h in rr)))
        if not hist[-1][0]: break
        d=np.zeros_like(w)
        for i,arr in enumerate(lut): d|=arr[((w>>(8*i))&255).astype(np.uint8)]
        for axis in range(k):
            a=np.moveaxis(d,axis,0); o=np.empty_like(a)
            for i,nb in enumerate(moves): o[i]=np.bitwise_and.reduce(a[nb],axis=0)
            d=np.moveaxis(o,0,axis)
        new=w&d
        if np.array_equal(new,w): break
        w=new
    # Any empty row supplies a winning initial placement. Otherwise branch
    # on an optional robber point from a smallest fixed row if possible.
    if np.any(rr==0): return hist,True,None
    chosen=min(map(int,rr),key=int.bit_count)
    candidates=mask(ps[j] for j in range(m) if chosen>>j&1)&~S
    opts=candidates or (U&~S)
    p=min(pts(opts),key=lambda q:((N[q]&S).bit_count(),q)) if opts else None
    return hist,False,p

def spanrank(S):
    basis={}
    for p in pts(S):
        while p and p.bit_length() in basis: p^=basis[p.bit_length()]
        if p: basis[p.bit_length()]=p
    return len(basis)

def nodom(S,U,F,rank6):
    with Solver(name='g3') as sol:
        for p in pts(S): sol.add_clause([p])
        for h in F: sol.add_clause([-p for p in pts(int(h))])
        for a,b,c in I.combinations(pts(U),3):
            miss=U&~(N[a]|N[b]|N[c]|bit(a)|bit(b)|bit(c))
            sol.add_clause([-a,-b,-c,*pts(miss)])
        if rank6:
            for p in V: sol.add_clause(list(pts(N[p]&U)))
        while sol.solve():
            G=mask(p for p in sol.get_model() if p>0 and U&bit(p))
            C=component(next(pts(S)),G,N)
            if C==G:
                assert not np.any((P&np.uint64(ALL^G))==0)
                assert not rank6 or spanrank(G)==6
                return G
            rest=G&~C
            while rest:
                B=component(next(pts(rest)),rest,N); rest&=~B
                boundary=0
                for p in pts(B): boundary|=N[p]
                for p in pts(B): sol.add_clause([-p,*pts(boundary&U&~B)])
    return 0

def certify(S,U,F,adj,stats,depth=0):
    stats['nodes']+=1
    stats['depth']=max(stats['depth'],depth)
    h,clears,p=game(S,U,adj,3)
    if depth==0: stats['top rounds']=len(h)-1
    if clears:
        stats['cleared leaves']+=1
        stats['max leaf deletions']=max(stats['max leaf deletions'],len(h)-1)
        return True
    if depth==0: print("nonempty top union",list(pts(S)),"allowed",U.bit_count(),"fixed",h[-1],flush=True)
    if p is None:
        print("EXACT UNRESTRICTED SURVIVOR",list(pts(S)),h,flush=True)
        return False
    if depth>=9 or stats['nodes']>=200:
        stats['budget leaves']+=1
        return False
    outcomes=[]
    for T,B in ((S,U&~bit(p)),(S|bit(p),U)):
        reduced=reduce_domain(T,B,F)
        if reduced is None:
            stats['impossible leaves']+=1
            continue
        outcomes.append(certify(T,*reduced,stats,depth+1))
    return all(outcomes)

totals=Counter(); details=[]
for r,S,multiplicity in reps:
    U,F,adj=reduce_domain(S,ALL,P)
    G=nodom(S,U,F,False)
    if G:
        G6=nodom(S,U,F,True)
        totals['no-dom reps']+=1; totals['no-dom labels']+=multiplicity
        if G6:
            totals['rank6 no-dom reps']+=1; totals['rank6 no-dom labels']+=multiplicity
        print("no-dom seed",list(pts(S)),"weight",multiplicity,"model order/rank",
              (G.bit_count(),spanrank(G)),"spanning model",list(pts(G6)),flush=True)
    counts=Counter()
    ok=certify(S,U,F,adj,counts)
    totals['certified reps']+=ok; totals['certified labels']+=ok*multiplicity
    for j in ('nodes','cleared leaves','impossible leaves','budget leaves'): totals[j]+=counts[j]
    totals['max depth']=max(totals['max depth'],counts['depth'])
    totals['max leaf deletions']=max(totals['max leaf deletions'],counts['max leaf deletions'])
    if counts['nodes']!=1: details.append((list(pts(S)),multiplicity,dict(counts)))
print("binary (4,3) extension certificates:",dict(totals),"branched roots:",details)
T=mask([1,2,3,5,6,7,16,17,18,19,20,21,22,23,32,33,34,35,36,37,38,39,48,49,50,51,52,53,54,55])
assert component(1,T,N)==T
def domsets(k):
    for ss in I.combinations(pts(T),k):
        cover=0
        for p in ss: cover|=N[p]|bit(p)
        if cover&T==T: yield ss
print("30-point no-dom witness: rank",spanrank(T),"induced P6",int(np.count_nonzero((P&np.uint64(ALL^T))==0)),
      "first dominating quadruple",next(domsets(4),None),"dominating triples",sum(1 for _ in domsets(3)),
      "unrestricted W1,W2,W3",[game(T,T,N,k)[0] for k in (1,2,3)])
```
