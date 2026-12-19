```python
import time, random
from collections import Counter, deque
from itertools import combinations
from functools import reduce
from operator import and_
from math import comb, prod
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start=time.monotonic()
rng=random.Random(888610)
def edge(u,v): return (u,v) if u<v else (v,u)
def fe(F): return [edge(x,F[(i+1)%len(F)]) for i,x in enumerate(F)]
def expand(F,f,y):
    H=F[f]; j=H.index(y); u,v=H[j-1],H[(j+1)%7]
    n=1+max(max(T) for T in F); P=tuple(range(n+1,n+5))
    return F[:f]+[H[:j]+(n,)+H[j+1:]]+F[f+1:]+[(u,y)+P+(n,),(v,n)+P[::-1]+(y,)]

def core(F):
    rot={}
    for H in F:
        for i,v in enumerate(H): rot[v,H[i-1]]=H[(i+1)%len(H)]
    deg=Counter(v for v,u in rot)
    darts=sorted(d for d in rot if deg[d[0]]!=2)
    assert darts
    di={z:i for i,z in enumerate(darts)}
    flip=[]; turn=[]; invturn=[]; paths=[]; mp={}; chain=[]
    for j,(v,u) in enumerate(darts):
        w=v; z=u; P=[v,u]
        while deg[z]==2:
            w,z=z,rot[z,w]; P.append(z)
        r=di[z,w]; flip.append(r); turn.append(di[v,rot[v,u]])
        if j<r:
            ix=len(paths); paths.append([edge(a,b) for a,b in zip(P,P[1:])])
            for e in paths[-1]: mp[e]=ix
        chain.append(mp[edge(v,u)])
    invturn=[turn.index(i) for i in range(len(turn))]
    best=None; orders=set()
    for rt in (turn,invturn):
        for root in range(len(darts)):
            Q=[root]; ix={root:0}; key=[]
            for j in Q:
                for t in (flip[j],rt[j]):
                    if t not in ix: ix[t]=len(Q); Q.append(t)
                    key.append(ix[t])
            k=tuple(key)
            if best is None or k<best: best=k; orders=set()
            if k==best:
                orders.add(tuple(dict.fromkeys(chain[j] for j in Q)))
    lens=tuple(map(len,paths))
    def sig(L): return best,min(tuple(L[i] for i in a) for a in orders)
    return sig(lens),sig,paths,mp

def marked(F,paths,mp):
    m=len(paths)
    adj=[[] for _ in range(max(max(x) for x in F)+1)]
    for u,v in mp: adj[u].append(v); adj[v].append(u)
    cycles=set()
    def visit(P):
        if len(P)==7:
            if P[0] in adj[P[-1]] and P[1]<P[-1]:
                cycles.add(tuple(sorted({mp[e]+1 for e in fe(P)})))
        else:
            for v in adj[P[-1]]:
                if v>P[0] and v not in P: visit(P+[v])
    for u in range(len(adj)): visit([u])
    Q=list(range(1,m+1))+[m+i+1 for i,P in enumerate(paths) if len(P)>1]
    cs=list(cycles)+[[-j,j-m] for j in Q if j>m]
    for H in F:
        hs=set(mp[e]+1 for e in fe(H))
        xs=[j for j in Q if (j-1)%m+1 in hs]
        cs.extend([[-j for j in t] for t in combinations(xs,3)])
    cs+=CardEnc.equals(Q,len(F)//2+1,top_id=2*m,encoding=EncType.seqcounter).clauses
    with Solver(name='g3',bootstrap_with=cs) as s:
        while s.solve():
            X=set(s.get_model())&set(Q)
            c=[int(i+1 in X)+int(i+m+1 in X) for i in range(m)]
            yield c
            s.add_clause([-j for j in X])

def body(F,paths,counts):
    R=sorted(e for P,t in zip(paths,counts) for e in P[:t])
    n=max(max(H) for H in F)+1
    adj=[[] for _ in range(n+2*len(R))]; ex={}
    for j,(u,v) in enumerate(R):
        ex[u,v]=(n+2*j,n+2*j+1); ex[v,u]=ex[u,v][::-1]
    for P in paths:
        for u,v in P:
            T=(u,)+ex.get((u,v),())+(v,)
            for a,b in zip(T,T[1:]): adj[a].append(b); adj[b].append(a)
    rims=[]
    for H in F:
        X=tuple(z for i,u in enumerate(H) for z in (u,)+ex.get((u,H[(i+1)%7]),()))
        assert len(X) in (9,11)
        if len(X)==11: rims.append(X)
    assert len(rims)==2
    return adj,*rims

def words(P=()):
    if len(P)==11:
        if P[0]+P[-1] in (4,5): yield P
    else:
        for q in range(1,5):
            if not P or q+P[-1] in (4,5): yield from words(P+(q,))
W=np.array(list(words()),dtype=np.int16); N=len(W); full=(1<<N)-1
def pack(a): return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
def bits(x):
    while x:
        t=x&-x; yield t.bit_length()-1; x-=t
hubs=[sum(1<<j for j in t) for t in combinations(range(7),3)]
L=[[pack((W[:,i]>=3-r)&(W[:,i]<=4-r)) for r in range(4)] for i in range(11)]
def cover(C,U):
    x=0
    for h in hubs:
        x|=reduce(and_,(L[i][(C[v]&h).bit_count()] for i,v in enumerate(U)))
    return x

# tab[j,e,o] maps a first hub's parity distances to rim vertex j
# to four bit sets of second words permitting short hub-to-hub walks.
tab=np.empty((11,11,10,4),dtype=object)
for j in range(11):
    b=2*W[:,j]
    for e in range(11):
        for o in range(10):
            E=np.minimum(e+b,o+9-b); O=np.minimum(o+b,e+9-b)
            tab[j,e,o]=[pack(E<=2),pack(E<=4),pack(O<=3),pack(O<=5)]
def rows_for(adj,U,V):
    n=len(adj); D=np.empty((2,n,n),dtype=np.int16); D[0]=10; D[1]=9
    for u in set(U+V):
        D[0,u,u]=0; Q=deque([(u,0,0)])
        while Q:
            v,b,j=Q.popleft()
            if j<8:
                for z in adj[v]:
                    if D[1-b,u,z]>j+1:
                        D[1-b,u,z]=j+1; Q.append((z,1-b,j+1))
        assert D[1,u,u]==9
    def allowed(U):
        ok=np.ones(N,dtype=bool)
        for i,j in combinations(range(11),2):
            a,b=2*W[:,i],2*W[:,j]; e,o=D[:,U[i],U[j]]
            ok&=(a+b+o>=9)&(18-a-b+o>=9)&(abs(a-b)<=e)
        return ok
    A=allowed(U); B=pack(allowed(V))
    e,o=D[:,U,:][:,:,V]
    a=2*W[:,:,None]
    he=np.minimum(10,np.minimum(a+e,9-a+o).min(axis=1))
    ho=np.minimum(9,np.minimum(a+o,9-a+e).min(axis=1))
    bad=np.zeros((N,4),dtype=object)
    for j in range(11): bad|=tab[j,he[:,j],ho[:,j]]
    # Even and odd hub-to-hub distances are at least 2 and 3.
    notok=(bad[:,0]&bad[:,3])|(bad[:,1]&bad[:,2])
    return [B&~x if ok else 0 for x,ok in zip(notok,A)]

def screen(adj,U,V):
    rows=rows_for(adj,U,V); eligible=sum(x.bit_count() for x in rows)
    n=len(adj); cs=[]; solvers={}
    def atmost(xs,t):
        return [tuple(-x for x in z) for z in combinations(xs,t+1)] if t<len(xs) else []
    def atleast(xs,t):
        return list(combinations(xs,len(xs)-t+1)) if t>0 else []
    for u,Nb in enumerate(adj):
        xs=[7*u+i+1 for i in range(7)]
        cs+=atleast(xs,3)+atmost(xs,3)
        for v in Nb:
            if v<u: cs.extend([(-7*u-i-1,-7*v-i-1) for i in range(7)])
    def solver(r):
        if r not in solvers:
            ff=list(cs)
            for k,(rim,h) in enumerate(zip((U,V),((0,1,2),tuple(range(r))+tuple(range(3,6-r))))):
                for i,u in enumerate(rim):
                    xs=[7*u+j+1 for j in h]
                    for p in range(1,5):
                        g=7*n+44*k+4*i+p
                        ff.extend([(-g,)+z for z in atleast(xs,3-p)+atmost(xs,4-p)])
            solvers[r]=Solver(name='g4',bootstrap_with=ff)
        return solvers[r]
    nc=0; left=[]
    while True:
        candidates=[i for i,x in enumerate(rows) if x]
        if not candidates: break
        i=rng.choice(candidates); j=rng.choice(list(bits(rows[i])))
        guard=[7*n+4*z+int(p) for z,p in enumerate((*W[i],*W[j]))]
        for r in rng.sample(range(4),4):
            s=solver(r); s.conf_budget(3000)
            if s.solve_limited(assumptions=guard):
                pos=set(s.get_model()); C=[sum(1<<q for q in range(7) if 7*v+q+1 in pos) for v in range(n)]
                assert all(x.bit_count()==3 for x in C)
                assert all(not C[u]&C[v] for u,Nb in enumerate(adj) for v in Nb)
                a,b=cover(C,U),cover(C,V); assert a>>i&1 and b>>j&1
                for t in bits(a): rows[t]&=~b
                nc+=1
                break
        else:
            left.append((tuple(W[i]),tuple(W[j]))); rows[i]&=~(1<<j)
            if len(left)>=3: break
    for s in solvers.values(): s.delete()
    return eligible,nc,left

F=[tuple(range(7)),tuple(reversed(range(7)))]
cur=[(expand(F,0,0),[(0,0)])]
for d in range(3,6):
    nxt={}
    for F,seq in cur:
        cnt=Counter(v for H in F for v in H)
        for f,H in enumerate(F):
            for y in H:
                if cnt[y]==2:
                    G=expand(F,f,y); key=core(G)[0]
                    if key not in nxt: nxt[key]=(G,seq+[(f,y)])
    cur=list(nxt.values()); print("depth",d,"exact base plane-map classes",len(cur),flush=True)
    tested=set(); counts=Counter(); stopped=False
    for bi,(F,seq) in enumerate(cur):
        _,sig,paths,mp=core(F)
        for c in marked(F,paths,mp):
            counts["chain_patterns"]+=1
            counts["raw_repairs"]+=prod(comb(len(P),t) for P,t in zip(paths,c))
            key=sig([len(P)+2*t for P,t in zip(paths,c)])
            if key in tested: continue
            tested.add(key)
            adj,U,V=body(F,paths,c); eligible,nc,left=screen(adj,U,V)
            counts["profiles_on_representatives"]+=eligible
            counts["certifying_body_colorings"]+=nc
            if left:
                print("SURVIVOR",d,seq,sorted(e for P,t in zip(paths,c) for e in P[:t]),U,V,left,flush=True)
                stopped=True; break
            if time.monotonic()-start>235:
                stopped=True; break
        if stopped: break
        counts["base_classes_completed"]+=1
    print("depth",d,"COMPLETE" if not stopped else "PARTIAL","tested_repaired_maps",len(tested),
          dict(counts),"elapsed",round(time.monotonic()-start,1),flush=True)
    if stopped: break
```
