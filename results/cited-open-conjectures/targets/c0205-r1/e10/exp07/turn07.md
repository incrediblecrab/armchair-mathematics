```python
import itertools as it
import time, threading, hashlib
from collections import defaultdict, Counter
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Strengthen the square-family bound: can eight of the nine nonmatched
# edges in one component be critical? Also seek actual expanding
# completions with marked heavy edges, rather than only local witnesses.
start = time.monotonic()
sq = list(it.product(range(2), repeat=2))
shape = sq + [(0,2),(2,2),(2,3),(3,0),(3,4),(4,4)]
def shift(e,o):
    return e[0]+o,e[1]+o
fixed = {(0,0),(1,1)} | {shift(e,o) for o in (8,13) for e in shape}
mix = [(i,j) for i in range(18) for j in range(18) if (i<8)!=(j<8)]
pc = np.fromiter((i.bit_count() for i in range(1<<18)), np.int8)
valid = (pc>=1)&(pc<=15)
def mask(s):
    return sum(1<<i for i in s)
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b
def Ntab(B):
    t=np.zeros(1<<18,dtype=np.int32)
    for i,r in enumerate(B):
        b=1<<i
        np.bitwise_or(t[:b],r,out=t[b:2*b])
    return t

def certify(B,J,N):
    C=[mask(i for i,r in enumerate(B) if r>>j&1) for j in range(18)]
    inv={j:i for i,j in enumerate(J)}
    A=[mask(inv[j] for j in bits(r) if j!=J[i]) for i,r in enumerate(B)]
    assert not any(B[i].bit_count()==C[j].bit_count()==4 for i,j in enumerate(J))
    tight=list(map(int,np.flatnonzero(valid & (pc[N]-pc==3))))
    W={}
    for u in tight:
        for j in bits(int(N[u])):
            a=C[j]&u
            if a.bit_count()==1:
                W.setdefault((a.bit_length()-1,j),u)
    dels=[mask(c) for k in range(3) for c in it.combinations(range(18),k)]
    full=(1<<18)-1
    def reach(i,s):
        u=1<<i
        while True:
            t=u
            for a in bits(u):
                t|=A[a]
            t&=~s
            if t==u:
                return u
            u=t
    assert all(reach(i,s)==full^s for s in dels for i in bits(full^s))
    crit=[]
    rem=[]
    for i,r in enumerate(B):
        for j in bits(r^(1<<J[i])):
            b=inv[j]
            A[i]^=1<<b
            if (i,j) in W:
                u=W[i,j]
                s=mask(inv[z] for z in bits(int(N[u])^(1<<j))) & ~u
                assert s.bit_count()==2 and not (s|u)>>b&1 and not reach(i,s)>>b&1
                if i>=8 and j>=8:
                    crit.append((i,j,u,s))
            else:
                assert all(reach(i,s)>>b&1 for s in dels if not s&((1<<i)|(1<<b)))
                rem.append((i,b))
            A[i]^=1<<b
    return crit,rem,A

def test(matched,selected,secs,tag):
    pool=IDPool()
    f=[]
    def card(v,lo,hi):
        assert 0<=lo<=hi<=len(v)
        if lo:
            f.extend(CardEnc.atleast(v,lo,vpool=pool,encoding=EncType.seqcounter).clauses)
        if hi<len(v):
            f.extend(CardEnc.atmost(v,hi,vpool=pool,encoding=EncType.seqcounter).clauses)
    def both(x,y):
        z=pool.id()
        f.extend(([-z,x],[-z,y],[z,-x,-y]))
        return z
    def either(v):
        z=pool.id()
        f.append([-z,*v])
        f.extend([z,-x] for x in v)
        return z
    X={e:pool.id() for e in mix}
    M={e:pool.id() for e in mix+[shift(a,o) for o in (8,13) for a in sq]}
    for e in X:
        f.append([-M[e],X[e]])
    for e in matched:
        f.append([M[e]])
    for o in (8,13):
        card([M[shift(e,o)] for e in sq],1,1)
    for d in (0,1):
        for i in range(18):
            r=(4 if i<8 else 5)-sum(e[d]==i for e in fixed)
            card([x for e,x in X.items() if e[d]==i],r,r)
            card([x for e,x in M.items() if e[d]==i],1,1)
        for a in range(2,7):
            pre=[]
            for b in range(8,18):
                x,y=(X[a,b],X[a+1,b]) if not d else (X[b,a],X[b,a+1])
                f.append([*pre,-x,y])
                g=pool.id()
                f.extend(([g,*pre,x,y],[g,*pre,-x,-y]))
                pre=[-g]
        for u in range(1,256):
            if (u>>2).bit_count()>=5:
                v=[either([X[(b,a) if d else (a,b)] for a in bits(u)]) for b in range(8,18)]
                card(v,u.bit_count()+3-(u&3).bit_count(),10)

    adj=defaultdict(set)
    for i,j in selected:
        adj[i].add(18+j)
        adj[18+j].add(i)
    W={}
    for i,j in sorted(selected):
        if (i,j) in M:
            f.append([-M[i,j]])
        U=[pool.id() for _ in range(18)]
        T=[pool.id() for _ in range(18)]
        W[i,j]=U,T
        def side(a,b):
            seen={a}
            todo=[a]
            while todo:
                for v in adj[todo.pop()]:
                    if v!=b and v not in seen:
                        seen.add(v)
                        todo.append(v)
            return seen
        s,t=side(i,18+j),side(18+j,i)
        assert not s&t
        # Both sets of each witness have size >=3. For |U|=2 the
        # second row would be low and use all four nonfocal neighbors
        # of i; it needs >=3 high neighbors, while i has <=2 nonfocal
        # high neighbors. Transpose for T. Thus every tree leaf wastes
        # >=1 of its 13 units. Sum capacities on each side of the edge.
        cap=lambda z:15-len(z)-sum(len(adj[v])==1 for v in z)
        lo,hi=max(3,16-cap(t)),min(13,cap(s))
        card(T,lo,hi)
        card(U,16-hi,16-lo)
        card(U+T,16,16)
        f.extend(([U[i]],[T[j]]))
        for a,b in sorted(fixed-{(i,j)}):
            f.append([-U[a],-T[b]])
        for (a,b),x in X.items():
            f.append([-U[a],-T[b],-x])
        ul,tl=either(U[:8]),either(T[:8])
        for a in (0,1):
            f.append([-ul,-tl,U[a],T[a]])
        for d,(A,B,c) in enumerate(((U,T,i),(T,U,j))):
            for b in range(18):
                vv=[]
                ll=[]
                for a in range(18):
                    if a==c:
                        continue
                    e=(b,a) if d else (a,b)
                    if e in fixed:
                        z=A[a]
                    elif e in X:
                        z=both(A[a],X[e])
                    else:
                        continue
                    vv.append(z)
                    if a<8:
                        ll.append(z)
                f.append([B[b],*vv])
                if b>=8:
                    f.append([-ul,-tl,B[b],*ll])
    for a in adj:
        ws=[(U if a>=18 else T) for (i,j),(U,T) in W.items() if a in (i,18+j)]
        for x,y in it.combinations(ws,2):
            f.extend([-b,-c] for b,c in zip(x,y))
    digest=hashlib.sha256(repr(f).encode()).hexdigest()[:16]
    with Solver(name='g4',bootstrap_with=f,with_proof=True) as s:
        timer=threading.Timer(secs,s.interrupt)
        timer.start()
        cuts=0
        try:
            while True:
                ans=s.solve_limited(expect_interrupt=True)
                if ans is not True:
                    cnt=0
                    if ans is False:
                        with Solver(name='g3',bootstrap_with=f) as ck:
                            for line in it.chain(s.get_proof() or [],('0',)):
                                if line.startswith('d '):
                                    continue
                                c=list(map(int,line.split()))[:-1]
                                assert not ck.propagate(assumptions=[-z for z in c])[0]
                                ck.add_clause(c)
                                cnt+=1
                    print(tag,"status",ans,"RUP",cnt,"cuts",cuts,"input",digest,flush=True)
                    return ans
                m=set(s.get_model())
                B=[mask(j for j in range(18) if (i,j) in fixed or X.get((i,j),0) in m)
                   for i in range(18)]
                N=Ntab(B)
                fail=np.flatnonzero(valid & (pc[N]-pc<3))
                if not len(fail):
                    J=[next(j for j in range(18) if M.get((i,j),0) in m) for i in range(18)]
                    crit,rem,A=certify(B,J,N)
                    assert selected <= {(i,j) for i,j,u,t in crit}
                    print(tag,"SAT; 172 SCC passes, joint=0, heavy marked",len(crit),
                          "removable",len(rem),"B,M",B,J,"heavy (row,col,U,S)",crit,flush=True)
                    if not rem:
                        print("COUNTEREXAMPLE rows",A,flush=True)
                    return True
                # Every deficient rectangle must be hit in an expanding
                # completion; post only original edge literals.
                for u0 in fail[:32]:
                    u=int(u0)
                    t=list(bits(((1<<18)-1)^int(N[u])))[:16-u.bit_count()]
                    cl=[X[a,b] for a in bits(u) for b in t if (a,b) in X]
                    f.append(cl)
                    s.add_clause(cl)
                    cuts+=1
                if not timer.is_alive():
                    print(tag,"cut-loop timeout",flush=True)
                    return None
        finally:
            timer.cancel()
            timer.join()

# Obtain directly checked lower bounds on the attainable number marked.
order=[(2,3),(4,4),(1,1),(0,2),(3,0)]
for k in (1,2,3,4,5):
    ans=test([(8,8),(13,13)],{shift(e,o) for e in order[:k] for o in (8,13)},
             7,("paired marks",k))
    if ans is not True:
        break

# Transposition exchanges the two attached paths. Together with the
# indicated shore relabeling it identifies 36 cases in 19 orbits.
p=(0,1,4,2,3)
rev=lambda e:(p.index(e[1]),p[e[0]])
assert {rev(e) for e in shape}==set(shape)
cases=[(a,b) for a in sq for b in shape if a!=b and (a,b)<=(rev(a),rev(b))]
assert len(cases)==19
out=Counter()
for z,(a,b) in enumerate(cases):
    left=255-(time.monotonic()-start)
    if left<2:
        break
    secs=min(16,max(1,left/(len(cases)-z)))
    ans=test([shift(a,8)],{shift(e,8) for e in shape if e not in (a,b)},
             secs,("eight-of-nine; matched,omitted",a,b))
    out[ans]+=1
print("eight-of-nine orbit outcomes",dict(out),flush=True)
```
