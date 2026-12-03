```python
from itertools import combinations, permutations
from collections import Counter
from math import factorial, prod
from hashlib import sha256
from time import monotonic
import numpy as np
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

# A separate exhaustion: start each forest with EVERY two-deletion cut.
# No initialization from any size-three leaf or endpoint size bounds.
V=range(14); ALL=(1<<14)-1
bc=np.array([i.bit_count() for i in range(ALL+1)],dtype=np.int16)
types=[(1,0,(),1),(0,1,(0,),1)]
for a in range(1,5):
    for b in range(1,5):
        orbits=Counter()
        for E in combinations(range(a*b),a+b-1):
            rows=[0]*b
            for z in E: rows[z//a]|=1<<(z%a)
            cols=[sum(r>>i&1 for r in rows) for i in range(a)]
            if 0 in rows or 0 in cols: continue
            if a+b+cols.count(1)+sum(r.bit_count()==1 for r in rows)>10: continue
            reach=1
            while True:
                k=reach
                for r in rows:
                    if r&reach: k|=r
                if k==reach: break
                reach=k
            if reach!=(1<<a)-1: continue
            canon=min(tuple(sorted(sum(((r>>j)&1)<<pi[j] for j in range(a)) for r in rows))
                      for pi in permutations(range(a)))
            orbits[canon]+=1
        for rows,k in sorted(orbits.items()):
            w,rem=divmod(factorial(a)*factorial(b),k); assert not rem
            types.append((a,b,rows,w))

def forests(p,q,h):
    def rec(j,a,b,c,T):
        if not c:
            if a==b==0: yield T
            return
        if not c<=a+b<=8*c or max(a,b)>4*c: return
        for i in range(j,len(types)):
            x,y,*_=types[i]
            if x<=a and y<=b: yield from rec(i,a-x,b-y,c-1,T+(i,))
    for T in rec(0,p,q,14-h,()):
        den=prod(types[i][3] for i in T)*prod(factorial(n) for n in Counter(T).values())
        w,rem=divmod(factorial(p)*factorial(q),den); assert not rem
        s=0; t=p; H=[]
        for i in T:
            a,b,rows,_=types[i]
            H.extend((t+j,s+k) for j,r in enumerate(rows) for k in range(a) if r>>k&1)
            s+=a; t+=b
        yield T,w,tuple(H)

X=[]; Y=[]
for a,b in combinations(V,2):
    rem=ALL^(1<<a)^(1<<b); x=(rem-1)&rem
    while x:
        X.append(x); Y.append(x^rem); x=(x-1)&rem
X=np.array(X,np.uint16); Y=np.array(Y,np.uint16)
assert len(X)==91*(2**12-2)
xin=[(X&(1<<i))!=0 for i in V]; yin=[(Y&(1<<i))!=0 for i in V]

def upward(M,n):
    z=np.zeros(1<<n,dtype=bool); z[M]=True
    for j in range(n):
        k=z.reshape(-1,2,1<<j); k[:,1,:]|=k[:,0,:]
    return z

def initial(p,l,H):
    q=14-p; P=(1<<p)-1
    xp,yp,xq,yq=bc[X&P],bc[Y&P],bc[X>>p],bc[Y>>p]
    c=np.zeros(len(X),np.uint8)
    for u,v in H: c+=xin[u]&yin[v]
    # The required P->Q arcs from rows in X and into columns in Y are disjoint.
    row=np.maximum(0,4-p+yp); col=np.maximum(0,4-q+xq)
    ok=(c==1)&(xp*row+yq*col<=l)&((xp==0)|(row<=l-2))&((yq==0)|(col<=l-2))
    deg=Counter(v for e in H for v in e)
    for v in V:
        if v<p: ok&=~yin[v]|(p-1-xp+deg[v]>=4)
        else: ok&=~xin[v]|(q-1-yq+deg[v]>=4)
    return [(X[z],Y[z]) for u,v in H for z in [ok&xin[u]&yin[v]]]

def consistency(p,l,H,D):
    # N[v] ranges over all same-part in-neighborhoods (P), respectively
    # out-neighborhoods (Q). Only necessary support tests are used.
    q=14-p; P=(1<<p)-1; I=[[i for i,e in enumerate(H) if v in e] for v in V]
    Hn=len(H); N=[]
    for v in V:
        n=p if v<p else q; selfbit=1<<(v if v<p else v-p); d=len(I[v])
        N.append(np.array([b for b in range(1<<n) if not b&selfbit
                           and 4<=b.bit_count()+d<=4+Hn-l-n],np.uint16))
    while all(len(x) for x,y in D) and all(len(z) for z in N):
        keep=[np.ones(len(x),bool) for x,y in D]
        kval=[np.ones(len(m),bool) for m in N]
        for v in V:
            head=v<p; g=int(not head); n=p if head else q; mask=(1<<n)-1
            J=I[v]; d=len(J); m=N[v]; within=upward(m,n)
            vals=[]; mins=[]; full=[]
            for i,(x,y) in enumerate(D):
                side,other=(x,y) if head else (y,x)
                restricted=(other&(1<<v))!=0
                b=(side&P) if head else (side>>p)
                keep[i]&=~restricted|within[mask^b]
                if np.all(restricted):
                    allowed=upward(b,n)
                    kval[v]&=allowed[mask^m]
                if i in J:
                    U=(bc[side],bc[b],bc[side]-bc[b])
                    vals.append(U); mins.append([int(z.min()) for z in U]); full.append(side)
            total=[sum(t[j] for t in mins) for j in range(3)]
            minN=int(bc[m].min()); maxN=min(13-total[0],n-1-total[1])
            kval[v]&=bc[m]<=maxN
            cap=(13-minN,n-1-minN,14-n)
            if d>1:
                up=[upward(M,14) for M in full]
                for a,i in enumerate(J):
                    for j in range(d):
                        if j!=a: keep[i]&=up[j][ALL^full[a]]
            for a,i in enumerate(J):
                for j in range(3):
                    keep[i]&=vals[a][j]<=cap[j]-total[j]+mins[a][j]
        if not all(np.any(z) for z in kval): return
        Nnew=[m[k] for m,k in zip(N,kval)]
        # Sum of internal in-degrees in P / out-degrees in Q, exactly.
        for vertices,target in [(range(p),3*p-l),(range(p,14),3*q-l)]:
            lows={v:int(bc[Nnew[v]].min()) for v in vertices}
            highs={v:int(bc[Nnew[v]].max()) for v in vertices}
            sm=sum(lows.values()); sx=sum(highs.values())
            if not sm<=target<=sx: return
            for v in vertices:
                z=bc[Nnew[v]]
                Nnew[v]=Nnew[v][(z>=target-sx+highs[v])&(z<=target-sm+lows[v])]
        if all(len(m)==len(t) for m,t in zip(N,Nnew)) and all(np.all(k) for k in keep):
            return D,N
        N=Nnew; D=[(x[k],y[k]) for (x,y),k in zip(D,keep)]

def encode(p,l,H,D,N):
    pool=IDPool(); C=[]
    def cap(xs,b):
        if b<0: C.append([])
        elif not b: C.extend([[-i] for i in xs])
        elif b<len(xs): C.extend(CardEnc.atmost(xs,b,vpool=pool).clauses)
    def interval(xs,lb,ub): cap(xs,ub); cap([-i for i in xs],len(xs)-lb)
    A={(u,v):pool.id() for u in V for v in V if u!=v and (u<p or v>=p or (u,v) in H)}
    C.extend([[A[e]] for e in H])
    for v in V:
        # Extensional table for every high endpoint; this enforces its high
        # degree and within-part choices without a cardinality approximation.
        sel=[pool.id() for _ in N[v]]; C.append(sel)
        for t,m in zip(sel,map(int,N[v])):
            for j in (range(p) if v<p else range(p,14)):
                if j==v: continue
                a=A[j,v] if v<p else A[v,j]; bit=j if v<p else j-p
                C.append([-t,a if m>>bit&1 else -a])
        low=[a for (u,w),a in A.items() if (u==v if v<p else w==v)]
        interval(low,3,3)
    L={e:a for e,a in A.items() if e[0]<p<=e[1]}
    interval(list(L.values()),l,l)
    for v in V: cap([a for e,a in L.items() if v in e],l-2)
    for s,t in combinations(V,2): C.append([a for e,a in L.items() if s not in e and t not in e])
    XX=[]; YY=[]
    for i,(u,v) in enumerate(H):
        B=[pool.id() for _ in V]; F=[pool.id() for _ in V]; S=[pool.id() for _ in V]
        XX.append(B); YY.append(F)
        for a,b,c in zip(B,F,S): C.extend([[a,b,c],[-a,-b],[-a,-c],[-b,-c]])
        C.extend([[B[u]],[F[v]]]); interval(S,2,2)
        for e,a in A.items():
            if e!=(u,v): C.append([-B[e[0]],-F[e[1]],-a])
        for M,Z in zip(D[i],(B,F)):
            uniq=np.unique(M)
            interval(Z,int(bc[uniq].min()),int(bc[uniq].max()))
            union=int(np.bitwise_or.reduce(uniq)); inter=int(np.bitwise_and.reduce(uniq))
            for j,z in enumerate(Z):
                if inter>>j&1: C.append([z])
                if not union>>j&1: C.append([-z])
            if len(uniq)<=150:
                sels=[pool.id() for _ in uniq]; C.append(sels)
                for k,mask in zip(sels,map(int,uniq)):
                    C.extend([[-k,z if mask>>j&1 else -z] for j,z in enumerate(Z)])
    for i,(u,v) in enumerate(H):
        for j,(t,h) in enumerate(H[:i]):
            if t==u: C.extend([[-a,-b] for a,b in zip(YY[i],YY[j])])
            if h==v: C.extend([[-a,-b] for a,b in zip(XX[i],XX[j])])
    return C,A

def modelcheck(p,l,H,A,M):
    pos=set(M); E={e for e,a in A.items() if a in pos}
    G=nx.DiGraph(); G.add_nodes_from(V); G.add_edges_from(E)
    cuts=set(); cert={}; nchecks=0
    for k in range(3):
        for S in combinations(V,k):
            T=G.subgraph(set(V)-set(S)).copy(); nchecks+=1
            if not nx.is_strongly_connected(T):
                X=next(x for x in nx.strongly_connected_components(T)
                       if all(v in x for u in x for v in T[u]))
                cuts.add(tuple(a for (u,v),a in A.items() if u in X and v in set(T)-X))
            elif k==2:
                for e in H:
                    u,v=e
                    if e in cert or u in S or v in S: continue
                    T.remove_edge(*e); X={u}|nx.descendants(T,u); Y=set(T)-X
                    if v in Y:
                        assert {f for f in E if f[0] in X and f[1] in Y}=={e}
                        cert[e]=(sorted(X),S,sorted(Y))
                    T.add_edge(*e)
    if not cuts:
        assert nchecks==106 and len(cert)==len(H)
        assert all((G.out_degree(v)==3 and G.in_degree(v)>=4) if v<p else
                   (G.in_degree(v)==3 and G.out_degree(v)>=4) for v in V)
        print("CANDIDATE",p,l,sorted(E),nchecks,cert,flush=True)
    return cuts

digest=sha256()
def certified(profile,T,H,D,N):
    p,q,l,h=profile; C,A=encode(p,l,H,D,N); extras=0
    while True:
        with Solver(name='g4',bootstrap_with=C,with_proof=True) as s:
            if not s.solve():
                proof=s.get_proof(); break
            cuts=modelcheck(p,l,H,A,s.get_model())
            if not cuts: return 'SAT',0,extras
            C.extend(sorted(cuts)); extras+=len(cuts)
    digest.update(repr((profile,T,H,C)).encode())
    steps=0
    with Solver(name='m22',bootstrap_with=C) as check:
        for line in list(proof)+['0']:
            if line.startswith('d'): continue
            row=list(map(int,line.split())); assert row[-1]==0; clause=row[:-1]
            ok,_=check.propagate(assumptions=[-z for z in clause])
            assert not ok,('not RUP',profile,T,steps,line)
            digest.update((line+'\n').encode()); steps+=1
            check.add_clause(clause)
            if not clause: break
    return 'RUP',steps,extras

start=monotonic()
profiles=[(p,14-p,l,h) for p in (7,6) for l in range(3,13-(14-p)) for h in range(14-p+l,13)]
def run():
    for prof in profiles:
        p,q,l,h=prof; stages=Counter(); weights=Counter(); additions=extra=0
        for T,w,H in forests(p,q,h):
            D=initial(p,l,H)
            if any(not len(x) for x,y in D): ans='no local cut'
            else:
                r=consistency(p,l,H,D)
                if r is None: ans='no joint support'
                else:
                    ans,n,k=certified(prof,T,H,*r); additions+=n; extra+=k
                    if ans=='SAT': return
            stages[ans]+=1; weights[ans]+=w
            if prof==(7,7,3,10):
                G=nx.Graph(); G.add_edges_from(H)
                if len(nx.max_weight_matching(G,maxcardinality=True))==7:
                    print("reserved PM",T,w//factorial(7),ans,flush=True)
            if monotonic()-start>265:
                print("PARTIAL",prof,dict(stages),additions,extra,digest.hexdigest(),flush=True)
                return
        print(prof,"reps",dict(stages),"labeled",dict(weights),"RUP additions",additions,
              "connectivity cuts",extra,"sec",round(monotonic()-start,1),flush=True)
    print("checked CNF and proof digest",digest.hexdigest())
run()
```
