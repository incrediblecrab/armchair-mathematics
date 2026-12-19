```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter
from time import monotonic
from threading import Timer
from hashlib import sha256
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
import numpy as np

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b

def add(A,m):
    return tuple(a|(((m>>i)&1)<<len(A)) for i,a in enumerate(A))+(m,)

def paths(A,k,limit=None):
    def go(v,rest,p):
        if len(p)==k:
            if p[0]<p[-1]: yield p
            return
        tail=rest&~A[v]&~(1<<v)
        for w in bits(A[v]&rest):
            yield from go(w,tail,p+(w,))
    full=(1<<len(A))-1
    for i in range(len(A)):
        yield from go(i,full^(1<<i),(i,))

def p6(A):
    return next(paths(A,6),None) is not None

def proj(m,I):
    return sum(((m>>i)&1)<<j for j,i in enumerate(I))

# Six-vertex lookup. For each graph on the first three vertices and
# three incidence columns, return the mask of allowed edge patterns on
# the last three vertices. A six-set is a path iff some ordering makes
# the five consecutive pairs exactly its edges.
from itertools import permutations
pair6=list(combinations(range(6),2))
bm={p:1<<i for i,p in enumerate(pair6)}
pathgraphs={sum(bm[tuple(sorted(t))] for t in zip(p,p[1:])) for p in permutations(range(6))}
pair3=list(combinations(range(3),2))
def inside(e,base):
    return sum(bm[i+base,j+base] for z,(i,j) in enumerate(pair3) if e>>z&1)
def cross(m,j):
    return sum(bm[i,j+3] for i in bits(m))
tab={}
for f,x,y,z in product(range(8),repeat=4):
    base=inside(f,0)|cross(x,0)|cross(y,1)|cross(z,2)
    tab[f,x,y,z]=sum(1<<e for e in range(8) if (base|inside(e,3)) not in pathgraphs)
edgepat=[sum(1<<e for e in range(8) if e>>j&1) for j in range(3)]

def experiment(H,n,d,seconds,name):
    start=monotonic(); h=len(H); pool=IDPool()
    s=Solver(name='g4')
    rows=[m for m in range(1,1<<h) if m.bit_count()<=d and
          all(H[i].bit_count()<d for i in bits(m)) and not p6(add(H,m))]
    m=len(rows); R=range(m); P=[pool.id() for _ in R]
    # One representative per present type. Real representative edges E
    # are distinct from universally forced complete joins D.
    E={ij:pool.id() for ij in combinations(R,2)}
    D={ij:pool.id() for ij in E}
    def atmost(L,b):
        if b<0: s.add_clause([])
        elif b<len(L):
            s.append_formula(CardEnc.atmost(L,b,vpool=pool,encoding=EncType.seqcounter).clauses)
    atmost(P,n-h)
    for i in range(h):
        atmost([P[j] for j in R if rows[j]>>i&1],d-H[i].bit_count())
    opt={}
    for (i,j),e in E.items():
        o=sum(1<<v for v in (0,1) if not p6(add(add(H,rows[i]),rows[j]|(v<<h))))
        opt[i,j]=o
        if not o: s.add_clause([-P[i],-P[j]])
        if not o&2: s.add_clause([-e])
        if not o&1: s.add_clause([-P[i],-P[j],D[i,j]])
        s.add_clause([-D[i,j],e])
        for p in (P[i],P[j]): s.add_clause([-e,p])
    for i in R:
        atmost([e for ij,e in E.items() if i in ij],d-rows[i].bit_count())
    triples3=[(sum(1<<j for j,(a,b) in enumerate(pair3) if H[I[a]]>>I[b]&1),
               [proj(x,I) for x in rows]) for I in combinations(range(h),3)]
    ternary={}; stat=Counter()
    for i,j,k in combinations(R,3):
        pairs=((i,j),(i,k),(j,k))
        allow=255
        for a,p in enumerate(pairs):
            if not opt[p]&2: allow&=255^edgepat[a]
            if not opt[p]&1: allow&=edgepat[a]
        prior=allow
        for f,pr in triples3:
            allow&=tab[f,pr[i],pr[j],pr[k]]
            if not allow: break
        stat[('impossible' if not allow else 'stronger' if allow!=prior else 'same')]+=1
        neg=[-P[i],-P[j],-P[k]]
        if not allow:
            s.add_clause(neg)
            continue
        if allow==prior: continue
        ternary[i,j,k]=allow
        for z in bits(prior&~allow):
            s.add_clause(neg+[(-E[p] if z>>a&1 else E[p]) for a,p in enumerate(pairs)])
        for a,p in enumerate(pairs):
            if opt[p]==3 and not allow&~edgepat[a]:
                s.add_clause(neg+[D[p]])
    print(name,"rows",m,"pair options",dict(Counter(opt.values())),"ternary",dict(stat),
          "setup seconds",round(monotonic()-start,2),flush=True)

    # Introduce the no-dominating-triple obligations on demand. A cop on
    # a row representative is not credited with capturing its own type.
    # This permits arbitrary multiplicities, even when n leaves no room.
    def adj(i,j):
        if j<i: i,j=j,i
        if i<h:
            return bool((H[i]>>j)&1) if j<h else bool((rows[j-h]>>i)&1)
        if i==j: return False
        return D[i-h,j-h]
    obligations=set()
    def require(C):
        if C in obligations: return
        obligations.add(C)
        clause=[-P[i-h] for i in C if i>=h]
        for j in range(h+m):
            A=[adj(i,j) for i in C]
            if j<h and j in C or any(z is True for z in A): continue
            L=([-q for q in A if type(q) is int]+([P[j-h]] if j>=h else []))
            if not L: return
            if len(L)==1: clause.append(L[0])
            else:
                z=pool.id()
                for q in L: s.add_clause([-z,q])
                clause.append(z)
        s.add_clause(clause)
    for c in combinations(range(h),3): require(c)

    # Fixed-support guard game, still with arbitrary copy multiplicities.
    def game(F,B,take):
        v=len(F); full=(1<<v)-1
        safe=np.array([full&~z for z in take],dtype=np.uint64)
        S=safe[:,None,None]&safe[None,:,None]&safe[None,None,:]
        M=[list(bits(z|1<<i)) for i,z in enumerate(F)]
        tabs=[]
        for base in range(0,v,8):
            t=[0]*256
            for z in range(1,256):
                b=z&-z; j=base+b.bit_length()-1
                t[z]=t[z^b]|((B[j]|1<<j) if j<v else 0)
            tabs.append(np.array(t,dtype=np.uint64))
        rd=0
        while S.all():
            U=tabs[0][S&255]
            for j,t in enumerate(tabs[1:],1): U|=t[(S>>(8*j))&255]
            for j in range(3):
                X=U.swapaxes(0,j)
                U=np.stack([np.bitwise_and.reduce(X[ds],axis=0) for ds in M]).swapaxes(0,j)
            T=S&U
            if np.array_equal(T,S): return False,rd
            S=T; rd+=1
        return True,rd
    ledger=Counter(); digest=sha256(); t0=monotonic()
    timer=Timer(seconds,s.interrupt); timer.daemon=True; timer.start()
    try:
        while monotonic()-t0<seconds:
            ans=s.solve_limited(expect_interrupt=True)
            if ans is not True:
                print(name,"UNSAT" if ans is False else "budget",dict(ledger),
                      "obligations",len(obligations),"digest",digest.hexdigest(),flush=True)
                return
            model=s.get_model()
            sel=[i for i in R if model[P[i]-1]>0]
            I=list(range(h))+[h+i for i in sel]
            A=H
            for i in sel: A=add(A,rows[i])
            F=list(A); B=list(A); actual=list(A)
            opts={(i,j):opt[i,j] for i,j in combinations(sel,2)}
            for q in combinations(sel,3):
                mask=ternary.get(q)
                if mask is None: continue
                for a,p in enumerate(combinations(q,2)):
                    if not mask&edgepat[a]: opts[p]&=1
                    if not mask&~edgepat[a]: opts[p]&=2
            def join(G,i,j):
                G[i]|=1<<j; G[j]|=1<<i
            for a,b in combinations(range(h,len(I)),2):
                p=I[a]-h,I[b]-h
                assert opts[p]
                if opts[p]==2: join(F,a,b)
                if opts[p]&2: join(B,a,b)
                if model[E[p]-1]>0: join(actual,a,b)
            take=[z|((1<<i) if i<h else 0) for i,z in enumerate(F)]
            full=(1<<len(I))-1
            dom=[tuple(I[z] for z in c) for c in combinations(range(len(I)),3)
                 if take[c[0]]|take[c[1]]|take[c[2]]==full]
            if dom:
                assert any(c not in obligations for c in dom)
                for c in dom: require(c)
                ledger['domination batches']+=1
                continue
            bad=list(paths(actual,6))
            if bad:
                for p in bad:
                    outside=sorted(I[z]-h for z in p if z>=h)
                    s.add_clause([-P[i] for i in outside]+[
                        (-E[i,j] if model[E[i,j]-1]>0 else E[i,j])
                        for i,j in combinations(outside,2)])
                ledger['representative P6 batches']+=1
                ledger['P6 cuts']+=len(bad)
                continue
            w,rd=game(F,B,take)
            digest.update(repr((sel,rd,w)).encode())
            if not w:
                print(name,"open support, not a counterexample",tuple(rows[i] for i in sel),
                      "core adjacency",actual,"rounds",rd,"ledger",dict(ledger),flush=True)
                return
            ledger['switch win '+str(rd)]+=1
            # This exclusion is for the support, not just this core graph.
            st=set(sel)
            s.add_clause([(-P[i] if i in st else P[i]) for i in R])
        print(name,"budget",dict(ledger),"obligations",len(obligations),
              "digest",digest.hexdigest(),flush=True)
    finally:
        timer.cancel(); s.delete()

C=tuple((1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6))
experiment(C,24,13,80,"C6 n<=24 Delta<=13")
experiment(C,24,9,35,"C6 n<=24 Delta<=9")
# Independent biclique branches. Delta=6 forces absence of within-side
# edges on the side opposite the size-six side, but NOT on the latter.
# The displayed cases explicitly specify the entire induced anchor.
def bic(a,b,internal=()):
    H=[((1<<b)-1)<<a]*a+[(1<<a)-1]*b
    for i,j in internal: H[i]|=1<<j; H[j]|=1<<i
    return tuple(H)
for a,b,inside in ((3,4,()),(3,5,()),(3,6,()),(2,5,()),(1,5,((1,2),))):
    experiment(bic(a,b,inside),24,6,10,("biclique",a,b,inside))
```
