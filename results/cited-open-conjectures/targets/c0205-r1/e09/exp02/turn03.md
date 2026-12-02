```python
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc
import hashlib

X, Y, V = range(6), range(6,14), range(14)
FULL = 16383
def mask(it): return sum(1 << i for i in it)
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b
def arc(i,j): return 1+14*i+j
def orbits():
    rep, wt = {}, Counter()
    for v in X:
        for u in Y:
            for a,b in combinations([i for i in Y if i!=u],2):
                l = mask((u,a,b))
                for ss in combinations([i for i in V if i!=v and not l>>i&1],2):
                    s = mask(ss)
                    r = tuple(3 if i in (v,u) else 2 if s>>i&1 else 1 if l>>i&1 else 0 for i in V)
                    key = (tuple(sorted((r[i],r[i+6]) for i in range(3))),
                           tuple(sorted(r[3:6])),tuple(sorted(r[9:])))
                    rep.setdefault(key,(u,v,l,s))
                    wt[key]+=1
    return [(rep[k],wt[k]) for k in sorted(rep)]
def base(rep):
    u,v,l,s=rep
    d={(i,j):None for i in V for j in V}
    for i in V: d[i,i]=0
    for i in X:
        for j in Y: d[i,j]=int(i<3 and i+6==j)
        if i!=v: d[i,v]=1
    for i in bits(l):
        for j in bits(FULL^(l|s)): d[i,j]=int((i,j)==(u,v))
    groups=[([(i,j) for j in V],3 if i in X else 4) for i in V]
    groups += [([(i,j) for i in V],(6 if j==v else 4) if j in X else 3) for j in V]
    def margin(es,k):
        free=[e for e in es if d[e] is None]
        n=k-sum(d[e]==1 for e in es)
        assert 0<=n<=len(free)
        return free,n
    while True:
        changed=False
        for es,k in groups:
            free,n=margin(es,k)
            if free and n in (0,len(free)):
                for e in free: d[e]=int(n!=0)
                changed=True
        if not changed: break
    F=[[arc(*e) if a else -arc(*e)] for e,a in d.items() if a is not None]
    pool=IDPool(start_from=197)
    for es,k in groups:
        free,n=margin(es,k)
        if free: F.extend(CardEnc.equals([arc(*e) for e in free],n,vpool=pool).clauses)
    return F,pool,d
def reach(A,m,i):
    vis=q=1<<i
    while q:
        b=q&-q; q^=b
        add=A[b.bit_length()-1]&m&~vis
        vis|=add; q|=add
    return vis
PAIRS=[FULL^(1<<i)^(1<<j) for i,j in combinations(V,2)]
def strong(sol,ass):
    while sol.solve(assumptions=ass):
        pos=set(a for a in sol.get_model() if 0<a<=196)
        A=[mask(j for j in V if arc(i,j) in pos) for i in V]
        B=[mask(i for i in V if A[i]>>j&1) for j in V]
        bad=set()
        for m in PAIRS:
            i=(m&-m).bit_length()-1
            for rev,H in enumerate((A,B)):
                l=reach(H,m,i)
                if l!=m: bad.add((m^l,l) if rev else (l,m^l))
        if not bad: return A
        for l,r in sorted(bad):
            sol.add_clause([arc(i,j) for i in bits(l) for j in bits(r)])
    return None
def critical(A):
    good=set()
    for i in Y:
        for j in bits(A[i]&63):
            B=A.copy(); B[i]^=1<<j
            if any(not reach(B,m,i)>>j&1 for m in PAIRS if m>>i&1 and m>>j&1):
                good.add((i,j))
    return good
def guest(F,p,d,E):
    L,R,S=([p.id() for _ in V] for a in range(3))
    for i in V:
        F.extend([[L[i],R[i],S[i]],[-L[i],-R[i]],[-L[i],-S[i]],[-R[i],-S[i]]])
    F.extend(CardEnc.equals(S,2,vpool=p).clauses)
    sel={e:p.id() for e in E}
    F.extend(CardEnc.equals(list(sel.values()),1,vpool=p).clauses)
    for (i,j),q in sel.items(): F.extend([[-q,L[i]],[-q,R[j]],[-q,arc(i,j)]])
    for (i,j),val in d.items():
        if val==0: continue
        cl=[-L[i],-R[j]]
        if val is None: cl.append(-arc(i,j))
        if (i,j) in sel: cl.append(sel[i,j])
        F.append(cl)
    return sel
def one(rep):
    F,p,d=base(rep)
    u,v,_,_=rep
    E=[(i,j) for i in Y for j in X if j!=v and d[i,j]!=0]
    with Solver(name='cadical195',bootstrap_with=F) as sol:
        best=strong(sol,[])
    assert best is not None
    good=critical(best)-{(u,v)}
    lo=len(good)
    FF=list(F)
    sel=guest(FF,p,d,E)
    with Solver(name='cadical195',bootstrap_with=FF) as sol:
        for e in E:
            if e in good: continue
            A=strong(sol,[sel[e]])
            if A is not None:
                cert=critical(A)
                assert e in cert and (u,v) in cert
                cert.remove((u,v))
                good.update(cert)
                if len(cert)>lo: lo,best=len(cert),A
    hi=min(10,len(good))
    while hi>lo:
        FF=F+CardEnc.atleast([arc(*e) for e in sorted(good)],hi,vpool=p).clauses
        with Solver(name='cadical195',bootstrap_with=FF) as sol:
            A=strong(sol,[])
        if A is not None:
            cert=critical(A)-{(u,v)}
            assert cert<=good
            if len(cert)>lo: lo,best=len(cert),A
            break
        hi-=1
    return mask((i-6)*6+j for i,j in good),lo,hi,best

reps=orbits()
bitmap=bytes.fromhex("dfbb7d2f25b014e51496722390004000100001080000400820000400")
active=[k for k in range(len(reps)) if bitmap[k//8]>>(k%8)&1]
assert len(reps)==222 and len(active)==60 and sum(w for _,w in reps)==45360
start=monotonic()
hist=Counter()
best=-1
audit=hashlib.sha256()
for count,k in enumerate(active,1):
    rep,wt=reps[k]
    supp,lo,hi,A=one(rep)
    j=(rep[3]&63).bit_count()
    row=f"{k}:{supp:x}:{lo}:{hi}"
    audit.update((row+"\n").encode())
    print(row,flush=True)
    hist[j,lo,hi]+=1
    if lo>best:
        best=lo
        print("ATTAINER",k,"root",rep,"A",A,"heavy-critical",sorted(critical(A)),flush=True)
    if monotonic()-start>235: break
print("completed",count,"of",len(active),"seconds",round(monotonic()-start,1),
      "distribution (S_X,achieved,upper)",sorted(hist.items()),
      "digest",audit.hexdigest(),flush=True)
```
