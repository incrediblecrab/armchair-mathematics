```python
import time, random
from collections import Counter, deque
from itertools import combinations
from functools import reduce
from operator import and_
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start=time.monotonic()
rng=random.Random(631196)
M=[sum(1<<j for j in c) for c in combinations(range(7),3)]
def reach(a,b,L):
    r=(a&b).bit_count()
    return r<=L//2 if L%2 else 3-r<=L//2

# Reverse an expansion whose two new faces are regular and whose two
# outside faces are not BOTH capped. Retain the lane on the capped side
# if there is one. Check extension for every retained terminal coloring.
for arms,long in [((1,1,1,1),7),((1,3,3,1),5),((3,1,1,3),5)]:
    uy,yv,uz,zv=arms
    options=[sum(reach(u,z,uz) and reach(v,z,zv) and reach(y,z,long) for z in M)
             for u in M for v in M for y in M if reach(u,y,uy) and reach(y,v,yv)]
    print("reverse gadget",arms,long,"assignments",len(options),"min extensions",min(options),flush=True)
    assert min(options)>0

def edge(u,v): return (u,v) if u<v else (v,u)
def fe(H): return [edge(x,H[(i+1)%7]) for i,x in enumerate(H)]
def expand(F,f,y):
    H=F[f]; j=H.index(y); u,v=H[j-1],H[(j+1)%7]
    n=1+max(map(max,F)); P=tuple(range(n+1,n+5))
    return F[:f]+[H[:j]+(n,)+H[j+1:]]+F[f+1:]+[(u,y)+P+(n,),(v,n)+P[::-1]+(y,)]
def core(F):
    rot={(v,H[i-1]):H[(i+1)%7] for H in F for i,v in enumerate(H)}
    deg=Counter(v for v,u in rot)
    darts=sorted(d for d in rot if deg[d[0]]!=2)
    di={z:i for i,z in enumerate(darts)}
    flip=[]; turn=[]; paths=[]; mp={}; chain=[]
    for j,(v,u) in enumerate(darts):
        w=v; z=u; P=[v,u]
        while deg[z]==2: w,z=z,rot[z,w]; P.append(z)
        r=di[z,w]; flip.append(r); turn.append(di[v,rot[v,u]])
        if j<r:
            paths.append([edge(a,b) for a,b in zip(P,P[1:])])
            for e in paths[-1]: mp[e]=len(paths)-1
        chain.append(mp[edge(v,u)])
    iturn=[turn.index(i) for i in range(len(turn))]
    best=None; orders=set()
    # Restrict canonical roots by a topology-only, reflection-aware invariant.
    opts=[((deg[v],deg[darts[flip[j]][0]],deg[darts[flip[t[j]]][0]]),j,t)
          for t in (turn,iturn) for j,(v,u) in enumerate(darts)]
    high=max(z[0] for z in opts)
    for inv,root,t in opts:
        if inv!=high: continue
        Q=[root]; ix={root:0}; key=bytearray()
        for j in Q:
            for a in (flip[j],t[j]):
                if a not in ix: ix[a]=len(Q); Q.append(a)
                key.append(ix[a])
        k=bytes(key)
        if best is None or k<best: best=k; orders=set()
        if k==best: orders.add(tuple(dict.fromkeys(chain[j] for j in Q)))
    def sig(L): return best,min(bytes(L[i] for i in a) for a in orders)
    return sig(list(map(len,paths))),sig,paths,mp

def diamonds(F,prev):
    deg=Counter(x for H in F for x in H); out=[]
    for i,j in combinations(range(len(F)),2):
        H,J=F[i],F[j]
        S=set(H)-set(J)
        if len(S)!=1: continue
        u=S.pop(); v=next(x for x in J if x not in H)
        P=tuple(H[(H.index(u)+k)%7] for k in range(1,7))
        Q=tuple(J[(J.index(v)+k)%7] for k in range(1,7))
        if P!=Q[::-1] or any(deg[x]!=2 for x in P[1:-1]): continue
        y,z=P[0],P[-1]
        if deg[y]!=3 or deg[z]!=3: continue
        a=[k for k,T in enumerate(F) if k not in (i,j) and y in T]
        b=[k for k,T in enumerate(F) if k not in (i,j) and z in T]
        if len(a)!=1 or len(b)!=1 or a==b: continue
        red=[tuple(y if x==z else x for x in T) for k,T in enumerate(F) if k not in (i,j)]
        if core(red)[0] in prev: out.append((i,j,a[0],b[0]))
    return out

def marked(F,paths,mp,ds):
    m=len(paths)
    adj=[[] for _ in range(max(map(max,F))+1)]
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
    slots=list(range(1,m+1))+[m+i+1 for i,P in enumerate(paths) if len(P)>1]
    cs=list(cycles)+[[-j,j-m] for j in slots if j>m]
    flags=list(range(2*m+1,2*m+len(F)+1))
    for f,H in enumerate(F):
        hs={mp[e] for e in fe(H)}
        xs=[j for j in slots if (j-1)%m in hs]; t=flags[f]
        cs.append(xs)
        cs.extend([[-j for j in tri] for tri in combinations(xs,3)])
        cs.extend([[-a,-b,t] for a,b in combinations(xs,2)])
        cs.extend([[-t]+[j for j in xs if j!=a] for a in xs])
    cs+=CardEnc.equals(flags,2,top_id=max(flags),encoding=EncType.seqcounter).clauses
    for i,j,a,b in ds:
        cs.extend([[flags[i],flags[j],flags[a]],[flags[i],flags[j],flags[b]]])
    with Solver(name='g3',bootstrap_with=cs) as s:
        while s.solve():
            X=set(slots)&set(s.get_model())
            assert len(X)==len(F)//2+1
            yield [int(i+1 in X)+int(i+m+1 in X) for i in range(m)]
            s.add_clause([-j for j in X])

def body(F,paths,c):
    R=sorted(e for P,t in zip(paths,c) for e in P[:t])
    n=max(map(max,F))+1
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
    return adj,*rims,R

def words(P=()):
    if len(P)==11:
        if P[0]+P[-1] in (4,5): yield P
    else:
        for q in range(1,5):
            if not P or q+P[-1] in (4,5): yield from words(P+(q,))
W=np.array(list(words()),dtype=np.int16); N=len(W)
def pack(a): return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
def bits(x):
    while x:
        t=x&-x; yield t.bit_length()-1; x-=t
L=[[pack((W[:,i]>=3-r)&(W[:,i]<=4-r)) for r in range(4)] for i in range(11)]
def cover(C,U):
    x=0
    for h in M:
        x|=reduce(and_,(L[i][(C[v]&h).bit_count()] for i,v in enumerate(U)))
    return x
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
                    if D[1-b,u,z]>j+1: D[1-b,u,z]=j+1; Q.append((z,1-b,j+1))
        assert D[1,u,u]==9
    def allowed(U):
        ok=np.ones(N,dtype=bool)
        for i,j in combinations(range(11),2):
            a,b=2*W[:,i],2*W[:,j]; e,o=D[:,U[i],U[j]]
            ok&=(a+b+o>=9)&(18-a-b+o>=9)&(abs(a-b)<=e)
        return ok
    A=allowed(U); B=pack(allowed(V))
    e,o=D[:,U,:][:,:,V]; a=2*W[:,:,None]
    he=np.minimum(10,np.minimum(a+e,9-a+o).min(axis=1))
    ho=np.minimum(9,np.minimum(a+o,9-a+e).min(axis=1))
    bad=np.zeros((N,4),dtype=object)
    for j in range(11): bad|=tab[j,he[:,j],ho[:,j]]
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
    nc=0
    while True:
        candidates=[i for i,x in enumerate(rows) if x]
        if not candidates: break
        i=rng.choice(candidates); j=rng.choice(list(bits(rows[i])))
        guard=[7*n+4*z+int(p) for z,p in enumerate((*W[i],*W[j]))]
        for r in rng.sample(range(4),4):
            s=solver(r); s.conf_budget(5500)
            if s.solve_limited(assumptions=guard):
                pos=set(s.get_model()); C=[sum(1<<q for q in range(7) if 7*v+q+1 in pos) for v in range(n)]
                assert all(x.bit_count()==3 for x in C)
                assert all(not C[u]&C[v] for u,Nb in enumerate(adj) for v in Nb)
                a,b=cover(C,U),cover(C,V); assert a>>i&1 and b>>j&1
                for t in bits(a): rows[t]&=~b
                nc+=1
                break
        else:
            for s in solvers.values(): s.delete()
            return eligible,nc,(W[i].tolist(),W[j].tolist())
    for s in solvers.values(): s.delete()
    return eligible,nc,None

F=expand([tuple(range(7)),tuple(reversed(range(7)))],0,0)
cur={core(F)[0]:(F,[(0,0)])}
for d in range(3,9):
    prev=cur; cur={}
    for F,seq in prev.values():
        cnt=Counter(v for H in F for v in H)
        for f,H in enumerate(F):
            for y in H:
                if cnt[y]==2:
                    G=expand(F,f,y); key=core(G)[0]
                    if key not in cur: cur[key]=(G,seq+[(f,y)])
    print("depth",d,"base classes",len(cur),flush=True)
    if d<6: continue
    seen=set(); irep=0; nprofiles=0; nc=0; irreducible_bases=0; complete=0; stopped=False
    for F,seq in cur.values():
        ds=diamonds(F,prev)
        assert ds
        if any(all(i in X or j in X or (a in X and b in X) for i,j,a,b in ds)
               for X in combinations(range(len(F)),2)):
            irreducible_bases+=1
            _,sig,paths,mp=core(F)
            for c in marked(F,paths,mp,ds):
                irep+=1
                key=sig([len(P)+2*t for P,t in zip(paths,c)])
                if key in seen: continue
                seen.add(key)
                adj,U,V,R=body(F,paths,c)
                count,k,left=screen(adj,U,V)
                if left:
                    print("UNRESOLVED",seq,R,U,V,left,flush=True)
                    stopped=True; break
                nprofiles+=count; nc+=k
                if time.monotonic()-start>248: stopped=True; break
        if stopped: break
        complete+=1
    print("depth",d,"PARTIAL" if stopped else "COMPLETE","bases_finished",complete,
          "bases_with_possible_irreducible_face_pair_visited",irreducible_bases,
          "irreducible_chain_patterns_seen",irep,"distinct_repaired_maps_screened",len(seen),
          "eligible_pairs_certified",nprofiles,"colorings",nc,"sec",round(time.monotonic()-start,1),flush=True)
    if stopped: break
```
