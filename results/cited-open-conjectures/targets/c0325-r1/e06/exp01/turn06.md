```python
from itertools import combinations as C
from functools import lru_cache
from collections import Counter
from hashlib import sha256
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
import zlib, base64

# Move the longest marked line G+p to infinity. The other N points
# describe N wires in an allowable sequence. A direction g in G is one
# simultaneous layer of disjoint reversals, not one layer per line through g.
R=((24,227),(76,148))
samples=[
 (22495,((5,10,48),(76,148,280,483))),
 (22496,((5,10,80),(76,148,280,483))),
 (22498,((5,80,136),(76,148,280,483))),
 (26100,((5,10,272),(243,396))),
 (26124,((6,9,288),(51,108,138,208,280,322,389)))]

def build(R,B):
    blocks=(tuple(range(8)),tuple(range(8,17)))
    color=lambda i:int(i>=8)
    E=tuple(range(17))
    groups=[]; cls={}; fin=[]; line={}
    for pts,(par,long) in zip(blocks,(R,B)):
        unpack=lambda m:tuple(x for j,x in enumerate(pts) if m>>j&1)
        P=list(map(unpack,par))
        P += [(i,) for i in pts if not any(i in T for T in P)]
        for T in P:
            for i in T:cls[i]=len(groups)
            groups.append(T)
        F=list(map(unpack,long))
        F += [(i,j) for i,j in C(pts,2) if cls[i]!=cls[j] and
              not any(i in A and j in A for A in F)]
        for T in F:
            for i,j in C(T,2):line[i,j]=line[j,i]=len(fin)
            fin.append(T)
    G=max(groups,key=len); own=color(G[0]); nopp=len(blocks[1-own])
    Q=tuple(i for i in E if i not in G)
    outside=[q for q in Q if color(q)==own]
    # All unmarked affine lines are either own-color secants missing G,
    # opposite secants owned outside G, or ordinary mixed pairs missing G.
    # An outside q accounts for b-deg(q)-sum_owned(|L|-1) lines of the
    # last two kinds. Unsafety makes the subtracted sum at least one.
    extra=sum(color(T[0])==own and not set(T)&set(G) for T in fin)
    extra+=sum(nopp-sum(q in T for T in fin)-1 for q in outside)
    K=len(G)+extra
    pool=IDPool(); ONE=pool.id('true'); F=[[ONE]]
    def add(*a):
        s=set(a)
        if ONE in s or any(-i in s for i in s):return
        s.discard(-ONE); F.append(sorted(s))
    def amo(A):
        if len(A)<6:
            for a,b in C(A,2):add(-a,-b)
        else:F.extend(CardEnc.atmost(A,1,vpool=pool,encoding=EncType.seqcounter).clauses)
    def ex(A):add(*A);amo(A)
    owners={};cells={(r,b):[] for r in blocks[0] for b in blocks[1]}
    for l,T in enumerate(fin):
        D=blocks[1-color(T[0])]; A=[]
        for q in D:
            u=owners[l,q]=pool.id(('owner',l,q)); A.append(u)
            if sum(q in W for W in fin)+len(T)>len(blocks[color(T[0])]):add(-u)
            for x in T:cells[min(x,q),max(x,q)].append(u)
        ex(A)
    for A in cells.values():amo(A)
    for q in E:add(*(v for (l,x),v in owners.items() if x==q))
    # -1 is the p-direction, outside the open half-turn; its wires have
    # constant relative order. Every other direction is a positive ID.
    events={}
    def event(key):
        if key not in events:events[key]=len(events)+1
        return events[key]
    anchor={g:event(('G',g)) for g in G}
    pair={}
    for i,j in C(Q,2):
        if cls[i]==cls[j]: a=-1
        elif color(i)==color(j):
            l=line[i,j]
            hits=[g for g in G if g in fin[l]]
            a=anchor[hits[0]] if hits else event(('L',l))
        else:a=event(('mixed',i,j))
        pair[i,j]=pair[j,i]=a
    def zero(i,j,k):
        A=(i,j,k); c=list(map(color,A))
        if len(set(c))==1:
            if len({cls[x] for x in A})==1:return ONE
            if cls[i]==cls[j]:return -ONE
            return ONE if k in fin[line[i,j]] else -ONE
        s=next(x for x in A if c.count(color(x))==1)
        h,t=[x for x in A if x!=s]
        return -ONE if cls[h]==cls[t] else owners[line[h,t],s]

    # D[a,t]: event a has occurred by layer t; H[a,t]: occurs exactly at t.
    D={};H={}
    for a in events.values():
        D[a,0]=-ONE;D[a,K]=ONE
        for t in range(1,K):D[a,t]=pool.id(('by',a,t))
        for t in range(1,K+1):
            h=H[a,t]=pool.id(('at',a,t));u=D[a,t-1];v=D[a,t]
            add(-u,v);add(-h,-u);add(-h,v);add(u,-v,h)
        add(*(H[a,t] for t in range(1,K+1)))
    # An unordered pair of events has equal layer iff the specified zero
    # holds. Repeated comparisons are coalesced before emitting their CNF.
    rules=set()
    def equal_iff(a,b,z):
        if a==b:add(z);return
        if a<0 or b<0:add(-z);return
        rules.add((min(a,b),max(a,b),z))
    for g,h in C(G,2):equal_iff(anchor[g],anchor[h],-ONE)
    for i,j in C(Q,2):
        for g in G:equal_iff(anchor[g],pair[i,j],zero(i,j,g))
    for i,j,k in C(Q,3):
        z=zero(i,j,k)
        for a,b in C((pair[i,j],pair[i,k],pair[j,k]),2):
            equal_iff(a,b,z)
    for a,b,z in sorted(rules):
        if z!=-ONE:
            for t in range(1,K):
                add(-z,-D[a,t],D[b,t]);add(-z,D[a,t],-D[b,t])
        if z!=ONE:
            for t in range(1,K+1):add(z,-H[a,t],-H[b,t])

    def lt(tag,i,j):
        return pool.id((tag,i,j)) if i<j else -pool.id((tag,j,i))
    init={(i,j):(lt('column',cls[i],cls[j]) if cls[i]!=cls[j] else lt('within',i,j))
          for i,j in C(Q,2)}
    # Permuting truly interchangeable labeled points loses no chirotope.
    FS=set(fin)
    for T in groups:
        for i,j in C(T,2):
            sw=lambda x:j if x==i else i if x==j else x
            if not all(tuple(sorted(sw(x) for x in W)) in FS for W in fin):continue
            if i in G:
                for t in range(1,K+1):add(-H[anchor[j],t],D[anchor[i],t-1])
            else:add(lt('within',i,j))
    # The sign of the projection comparison changes exactly once per pair.
    # Transitivity makes each layer a realizable permutation; equalities
    # above force intersecting flips to be precisely its collinear blocks.
    for t in range(K+1):
        order={}
        for i,j in C(Q,2):
            u=init[i,j];a=pair[i,j]
            if t==0 or a<0:v=u
            elif t==K:v=-u
            else:
                d=D[a,t];v=pool.id(('ord',i,j,t))
                add(u,d,-v);add(-u,-d,-v);add(u,-d,v);add(-u,d,v)
            order[i,j]=v
        for i,j,k in C(Q,3):
            a,b,c=order[i,j],order[j,k],order[i,k]
            add(-a,-b,c);add(a,b,-c)
    # Reverse the horizontal projection axis if necessary.
    i,j=next((i,j) for i,j in C(Q,2) if cls[i]!=cls[j]);add(init[i,j])
    return pool.top,F,(G,Q,K,H,pair,owners,fin)

start=monotonic()
for idx,B in samples:
    nv,F,data=build(R,B)
    G,Q,K,H,pair,owners,fin=data
    print('pair',1130,idx,'infinity',G,'wires/layers',len(Q),K,
          'variables/clauses',nv,len(F),flush=True)
    t=monotonic()
    with Solver(name='cadical195',bootstrap_with=F) as s:
        s.conf_budget(140000)
        res=s.solve_limited()
        print('result',res,'conflicts',s.accum_stats()['conflicts'],
              'seconds',round(monotonic()-t,2),flush=True)
        if res:
            M=set(s.get_model())
            print('owners',[next(q for (h,q),v in owners.items() if h==l and v in M)
                            for l in range(len(fin))])
            print('layers',[[a for (a,k),v in H.items() if k==t and v in M]
                             for t in range(1,K+1)],flush=True)
        if res is False and s.accum_stats()['conflicts']<10000:
            with Solver(name='g4',bootstrap_with=F,with_proof=True) as p:
                p.conf_budget(20000)
                if p.solve_limited() is False:
                    proof=('\n'.join(p.get_proof())+'\n').encode()
                    dim=(f'p cnf {nv} {len(F)}\n'+''.join(
                        ' '.join(map(str,c))+' 0\n' for c in F)).encode()
                    blob=zlib.compress(proof,6)
                    print('DIMACS/DRAT sha256',sha256(dim).hexdigest(),
                          sha256(proof).hexdigest(),'compressed bytes',len(blob))
                    if len(blob)<=1500:print(base64.b64encode(blob).decode())
    if monotonic()-start>235:break
```
