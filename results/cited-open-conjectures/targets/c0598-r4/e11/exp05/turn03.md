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
def path(first,last,S,A,k):
    if k==6:
        if first<last: yield S
        return
    for q in pts(A&N[last]):
        yield from path(first,q,S|bit(q),A&~N[last]&~bit(q),k+1)
P=np.fromiter((f for v in V for f in path(v,v,bit(v),ALL^bit(v),1)),np.uint64)
assert len(np.unique(P))==len(P)==725760

def restrict(S,U):
    F=P[(P&np.uint64(ALL^U))==0]&np.uint64(ALL^S)
    assert not np.any(F==0)
    tail=F&(F-np.uint64(1))
    singles=int(np.bitwise_or.reduce(F[tail==0],initial=np.uint64(0)))
    U &= ~singles
    F=np.unique(F[(F&np.uint64(singles))==0])
    tail=F&(F-np.uint64(1))
    pairs=set(map(int,F[(tail&(tail-np.uint64(1)))==0]))
    adj=N.copy()
    for f in pairs:
        a,b=pts(f)
        adj[a]&=~bit(b)
        adj[b]&=~bit(a)
    return U,F,pairs,adj

cy=[1,10,4,8,5,18]
def cm(p): return sum(pair(p,q)<<i for i,q in enumerate(cy))
S0=mask(cy+[16,36])
U,F,bad2,_=restrict(S0,ALL)
cases=[]
for a,b in I.combinations(pts((U&~S0)&N[16]),2):
    ms={42,cm(a),cm(b)}
    if len(ms)==3 and ms-{9,18,36,21,42} and (bit(a)|bit(b)) not in bad2:
        cases.append(('C',S0|bit(a)|bit(b),(10,4,8,18),1))
assert len(cases)==60

X=[18,19,22,23,26,27,30,31]; Y=[p^16 for p in X]
E=X+Y
emap={p:i for i,p in enumerate(E)}
shapes=[(5,2),(4,3)]
choices={(i,j):[(sum(1<<l for l in a+b),mask(E[l] for l in a+b))
                 for a in I.combinations(range(8),i) for b in I.combinations(range(8,16),j)]
         for i,j in shapes}
reps=set()
for r in (1,4,5,8,9,12,13):
    base=mask([16,32,33,r])
    F=P[(P&np.uint64(ALL^(base|mask(E))))==0]&np.uint64(ALL^base)
    bad=np.zeros(65536,dtype=bool)
    for f in np.unique(F): bad[sum(1<<emap[p] for p in pts(int(f)))]=True
    for l in range(16):
        a=bad.reshape(-1,2,1<<l)
        a[:,1,:]|=a[:,0,:]
    for i,j in shapes:
        for code,ws in choices[i,j]:
            if not bad[code] and ws&N[r]&mask(X) and ws&N[r]&mask(Y):
                reps.add((i,r,base|ws))
assert len(reps)==712
trans=[[0]+[p^(w if pair(p,w) else 0) for p in V] for w in range(1,16) if not pair(1,w)]
while reps:
    rep=min(reps); reps.remove(rep); stack=[rep]; weight=0
    while stack:
        i,r,S=stack.pop(); weight+=1
        for t in trans:
            q=(i,t[r],mask(t[p] for p in pts(S)))
            if q in reps:
                reps.remove(q); stack.append(q)
    i,r,S=rep
    cases.append((str(i),S,(16,32,33,r),weight))
print("root reps",Counter(t for t,*_ in cases),flush=True)

def components(S):
    while S:
        b=S&-S; seen=b
        while b:
            more=0
            for p in pts(b): more|=N[p]
            b=more&S&~seen
            seen|=b
        yield seen
        S&=~seen

def w3(S,U,adj,root):
    ps=list(pts(U)); ids={p:i for i,p in enumerate(ps)}
    cs=list(pts(S)); n=len(cs); m=len(ps)
    cl=[sum(1<<ids[q] for q in pts((adj[p]|bit(p))&U)) for p in ps]
    moves=[[j for j,q in enumerate(cs) if q==p or pair(p,q)] for p in cs]
    safe=np.array([((1<<m)-1)^cl[ids[p]] for p in cs],dtype=np.uint64)
    w=safe[:,None,None]&safe[None,:,None]&safe[None,None,:]
    rows=tuple(np.array(i) for i in zip(*I.combinations_with_replacement(range(n),3)))
    rt=tuple(cs.index(p) for p in root[:3]); rb=1<<ids[root[3]]
    lut=np.zeros(((m+7)//8,256),dtype=np.uint64)
    for i,arr in enumerate(lut):
        for j in range(1,256):
            b=j&-j; a=8*i+b.bit_length()-1
            arr[j]=arr[j-b]|np.uint64(cl[a] if a<m else 0)
    hist=[]
    while True:
        r=w[rows]
        hist.append((int(np.count_nonzero(r)),sum(int(h).bit_count() for h in r),int(bool(int(w[rt])&rb))))
        if hist[-1][0]==0: break
        d=np.zeros_like(w)
        for i,arr in enumerate(lut): d|=arr[((w>>(8*i))&255).astype(np.uint8)]
        for axis in range(3):
            a=np.moveaxis(d,axis,0); o=np.empty_like(a)
            for i,nb in enumerate(moves): o[i]=np.bitwise_and.reduce(a[nb],axis=0)
            d=np.moveaxis(o,0,axis)
        new=w&d
        if np.array_equal(new,w): break
        w=new
    return hist

def no_dom_model(S,U,F):
    # Every selected triple must miss at least one selected closed neighborhood witness.
    with Solver(name='g3') as sol:
        for p in pts(S): sol.add_clause([p])
        for f in F: sol.add_clause([-p for p in pts(int(f))])
        for a,b,c in I.combinations(pts(U),3):
            miss=U&~(N[a]|N[b]|N[c]|bit(a)|bit(b)|bit(c))
            sol.add_clause([-a,-b,-c,*pts(miss)])
        while sol.solve():
            G=mask(p for p in sol.get_model() if p>0 and U&bit(p))
            cc=list(components(G))
            if len(cc)==1:
                assert not np.any((P&np.uint64(ALL^G))==0)
                return G
            for B in cc:
                if B&S: continue
                boundary=0
                for p in pts(B): boundary|=N[p]
                for p in pts(B): sol.add_clause([-p,*pts(boundary&U&~B)])
    return 0

stats=Counter(); sizes={}; demos={}; rng=np.random.default_rng(20261204)
def record(t,kind,h):
    stats[t,kind,'tested']+=1
    stats[t,kind,'positive-fixed-rows']+=int(h[-1][0]>0)
    stats[t,kind,'root-fixed']+=h[-1][2]
    stats[t,kind,'max-deletions']=max(stats[t,kind,'max-deletions'],len(h)-1)
for t,S,root,weight in cases:
    assert len(list(components(S)))==1
    U,F,pairs,adj=restrict(S,ALL)
    G=S
    for p in rng.permutation(list(pts(U&~S))):
        test=G|bit(int(p))
        if not np.any((F&np.uint64(ALL^test))==0): G=test
    G=next(c for c in components(G) if c&S)
    assert not np.any((P&np.uint64(ALL^G))==0)
    for k,h in [('seed',w3(S,S,N,root)),('greedy',w3(G,G,N,root)),('union',w3(S,U,adj,root))]:
        record(t,k,h)
        if h[-1][2]:
            demos.setdefault((t,k),(list(pts(S)),list(pts(G)),root,h))
    T=no_dom_model(S,U,F)
    if T:
        stats[t,'nodom-weight']+=weight
        h=w3(T,T,N,root); record(t,'no-dom',h)
        demos.setdefault((t,'no-dom'),(list(pts(T)),root,h))
        if h[-1][0]: print("EXACT SURVIVOR",list(pts(T)),root,h,flush=True)
    sizes.setdefault(t,[]).append((G.bit_count(),U.bit_count()))
for t in ('C','5','4'):
    print(t,"greedy/union order ranges",[(min(a),max(a)) for a in zip(*sizes[t])],
          "weighted roots admitting a connected graph without a dominating triple:",stats[t,'nodom-weight'])
    for k in ('seed','greedy','union','no-dom'):
        print(k,[stats[t,k,j] for j in ('tested','positive-fixed-rows','root-fixed','max-deletions')])
print("examples (at most one per kind and test):",demos)
```
