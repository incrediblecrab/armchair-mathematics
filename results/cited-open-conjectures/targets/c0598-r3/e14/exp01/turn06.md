```python
import itertools as it, time
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def paths(A):
    def rec(p,free):
        if len(p)==6:
            if p[0]<p[-1]:
                yield p
            return
        a=A[p[-1]]
        for j in bits(a&free):
            yield from rec(p+(j,),free&~a)
    f=(1<<len(A))-1
    for i in range(len(A)):
        yield from rec((i,),f^(1<<i))

def copwin(A,t):
    while t.bit_count()>1:
        ns={i:(A[i]|1<<i)&t for i in bits(t)}
        i=next((i for i in ns if any(i!=j and not ns[i]&~ns[j] for j in ns)),None)
        if i is None: return False
        t^=1<<i
    return True

def trial(A):
    n=len(A); f=(1<<n)-1; Q=tuple(range(n))
    h=n; u=n+1
    H=tuple(range(n+2,n+10))
    B=tuple(range(n+10,n+10+(7 if n==7 else 8)))
    sides=(H,B); M=Q+H+B; nv=max(M)+1
    V=IDPool(); v=V.id; Y=v('true'); C=[[Y]]
    def cl(*ls):
        if Y not in ls: C.append([l for l in ls if l!=-Y])

    # Delete common neighbors, which cannot be safe first exits. Pad a
    # 7-element private side with an isolated ghost when using 8 slots.
    # A ghost has Q-mask zero, so can always be the first sorted slot.
    live={x:(v(('active',x)) if len(S)==8 and x==S[0] else Y)
          for S in sides for x in S}
    e=[[-Y]*nv for _ in range(nv)]
    for i in range(nv): e[i][i]=Y
    for i,j in it.combinations(range(nv),2):
        if j<n: z=Y if A[i]>>j&1 else -Y
        elif h in (i,j): z=live[j] if i==h and j in H else -Y
        elif u in (i,j): z=live[j] if i==u and j in B else -Y
        else:
            z=v(('edge',i,j))
            cl(-z,live.get(i,Y)); cl(-z,live.get(j,Y))
        e[i][j]=e[j][i]=z
    for i in M:
        ls=[z for j,z in enumerate(e[i]) if j!=i]
        b=8-ls.count(Y); ls=[z for z in ls if abs(z)!=Y]
        if len(ls)>b: C.extend(CardEnc.atmost(ls,b,vpool=V,encoding=EncType.seqcounter).clauses)
    for S in sides:
        for a,b in zip(S,S[1:]):
            eq=Y
            for q in reversed(Q):
                x,y=e[a][q],e[b][q]; t=v(('eq',a,q))
                cl(-eq,-x,y)
                cl(-eq,x,y,t); cl(-eq,-x,-y,t)
                eq=t

    N=[tuple(bits(A[i]|1<<i)) for i in Q]
    D=[0]*(1<<n)
    for m in range(1,len(D)):
        b=m&-m; D[m]=D[m^b]|b|A[b.bit_length()-1]
    def root(x): return (2,x)
    def chase(s,x,y): return (s,min(x,y),max(x,y))
    keys={root(x):(x,) for x in M}
    for s,S in enumerate(sides):
        for x,y in it.chain(it.combinations_with_replacement(Q,2),it.product(S,Q)):
            keys[chase(s,x,y)]=(x,y)
    P={k:[v(('P',k,r)) for r in Q] for k in keys}
    R={k:[v(('R',k,r)) for r in Q] for k in keys}
    for k,mob in keys.items():
        for r in Q:
            for c in mob: cl(-P[k][r],-e[c][r])
            reply=[P[k][t] for t in N[r]]
            if k[0]!=2:
                for b in sides[k[0]]:
                    z=v(('exit',k,r,b))
                    cl(-z,e[b][r])
                    for c in mob: cl(-z,-e[c][b])
                    reply.append(z)
            cl(-R[k][r],*reply)

    for x in M:
        cl(-live.get(x,Y),*P[root(x)])
        for y in M:
            if e[x][y]!=-Y:
                for r in Q: cl(-P[root(x)][r],-e[x][y],R[root(y)][r])
    for s,S in enumerate(sides):
        for y in Q:
            for r in Q:
                z=v(('depart',s,y,r))
                for b in S: cl(-z,-live[b],R[chase(s,b,y)][r])
                for x in M: cl(-P[root(x)][r],-e[x][y],z)
        batch={(x,y,r):v(('batch',s,x,y,r)) for x in S+Q for y in Q for r in Q}
        for x in S+Q:
            for y in Q:
                k=chase(s,x,y)
                for r in Q:
                    z=batch[x,y,r]
                    for t in N[y]: cl(-z,R[chase(s,x,t)][r])
                    for t in S+Q:
                        if e[x][t]!=-Y: cl(-P[k][r],-e[x][t],batch[t,y,r])
                    if x in S:
                        for t in N[y]: cl(-P[k][r],-live[x],R[root(t)][r])

    terr={}
    for m in range(f+1):
        rem=f^m; tt=[]
        while rem:
            T=rem&-rem
            while T!=(b:=D[T]&rem): T=b
            rem^=T
            if copwin(A,T): tt.append(T)
        terr[m]=tt

    def static(x,m):
        pre=[] if x<n else [-e[x][i] if m>>i&1 else e[x][i] for i in Q]
        for T in terr[m]:
            for S in sides:
                esc=[]
                for b in S:
                    if e[x][b]==Y: continue
                    z=v(('static',x,b,T))
                    cl(-z,-e[x][b]); cl(-z,*(e[b][t] for t in bits(T)))
                    esc.append(z)
                for r in bits(T): cl(-P[root(x)][r],*pre,*esc)
    for x in Q: static(x,A[x]|1<<x)
    for m in range(f+1):
        L=tuple(a|((m>>i&1)<<n) for i,a in enumerate(A))+(m,)
        guard=L[:n]+(m|1<<(n+1),1<<n)
        ok=next(paths(guard),None) is None
        if ok:
            N1=[a|1<<i for i,a in enumerate(L)]
            E=[f&~a for a in N1]
            while True:
                T=E.copy()
                for i,a in enumerate(N1):
                    for j in bits(a): T[i]&=D[E[j]]
                if T==E: break
                E=T
            ok=all(E)
        for x in H+B:
            if ok: static(x,m)
            else: cl(-live[x],*(-e[x][i] if m>>i&1 else e[x][i] for i in Q))

    pairs=list(it.combinations(range(6),2))
    edgevars=[(i,j,e[i][j]) for i,j in it.combinations(range(nv),2)]
    visits=cuts=0
    with Solver(name='g4',bootstrap_with=C) as sol:
        while sol.solve():
            visits+=1
            on=set(z for z in sol.get_model() if z>0)
            AA=[0]*nv
            for i,j,z in edgevars:
                if z in on: AA[i]|=1<<j; AA[j]|=1<<i
            new=set()
            for p in paths(AA):
                ll=[]
                for i,j in pairs:
                    z=e[p[i]][p[j]]
                    if abs(z)!=Y: ll.append(-z if j==i+1 else z)
                new.add(tuple(sorted(ll)))
            if not new: return visits,cuts,AA
            for ll in sorted(new): sol.add_clause(ll)
            cuts+=len(new)
    return visits,cuts,None

atlas=nx.graph_atlas_g(); start=time.monotonic()
stats=Counter(); survivors=[]; last=-1
for j,G in enumerate(atlas):
    if not (4<=len(G)<=7 and nx.is_connected(G)): continue
    A=tuple(sum(1<<k for k in G[i]) for i in range(len(G)))
    if copwin(A,(1<<len(A))-1) or next(paths(A),None) is not None: continue
    a,b,sol=trial(A)
    stats[len(A),'tested']+=1; stats[len(A),'models']+=a; stats[len(A),'cuts']+=b
    last=j
    if sol is not None:
        survivors.append(j)
        print("relaxation survivor",j,sol,flush=True)
    if sum(stats[n,'tested'] for n in range(4,8))%25==0:
        print("through",j,"seconds",round(time.monotonic()-start,1),"survivors",survivors,flush=True)
    if time.monotonic()-start>240: break
print("through",last,"(tested,models,path cuts) by Q order",
      {n:tuple(stats[n,k] for k in ('tested','models','cuts')) for n in range(4,8)},
      "survivors",survivors,flush=True)
```
