```python
import itertools, threading, time
from functools import lru_cache
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

V = [(i,j) for i in range(9) for j in range(9-i)]
I = [p for p in V if min(*p,8-sum(p))>0]
D = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def nbr(p):
    return {(p[0]+a,p[1]+b) for a,b in D} & set(V)
E = [(v,w) for v in V for w in sorted(nbr(v)) if v<w and len(nbr(v)&nbr(w))==2]
R = np.array([[int(p in (v,w))-int(p in nbr(v)&nbr(w)) for p in V] for v,w in E])
A = R[:,[V.index(p) for p in I]]
terms = [[(j,int(c)) for j,c in enumerate(row) if c] for row in A]

# Independently count the two concrete controls by exhausting LR tableaux.
# Recheck the vertex certificate with an exact nonzero tight minor.
import sympy as sp
controls = [
    ((3,3,3,1,1,0,0,0),(5,3,3,2,2,1,0,0),(5,5,5,4,3,2,2,1),
     [24,39,54,64,72,78,33,48,60,68,76,42,54,64,72,45,57,66,48,57,48]),
    ((4,4,4,1,1,0,0,0),(8,6,5,4,3,2,0,0),(8,8,8,6,5,3,3,1),
     [36,60,84,101,114,123,48,72,93,106,119,60,81,98,111,63,84,99,66,84,66])]
def lr(lam,mu,nu):
    @lru_cache(None)
    def row(i,used,prev):
        if i==8:
            return int(used==mu)
        w=nu[i]-lam[i]
        off=lam[i-1]-lam[i] if i else w
        a=[0]*8
        def put(k,left):
            if k<0:
                return row(i+1,tuple(x+y for x,y in zip(used,a)),tuple(a)) if not left else 0
            if left>off+sum(prev[:k]):
                return 0
            cap=min(left,mu[k]-used[k],used[k-1]-used[k] if k else left)
            z=0
            for u in range(max(0,left-off-sum(prev[:k-1])) if k else left,cap+1):
                a[k]=u
                z+=put(k-1,left-u)
            return z
        return put(i,w)
    return row(0,(0,)*8,(0,)*8)
for l,m,n,h in controls:
    H=np.array([h[I.index((i,j))] if (i,j) in I else
                3*(sum(l[:i]) if j==0 else sum(n[:j]) if i==0 else sum(l)+sum(m[:j]))
                for i,j in V])
    sl=R@H
    assert min(sl)>=0 and any(H%3)
    tight=np.flatnonzero(sl==0)
    piv=sp.Matrix(A[tight]).T.rref()[1]
    sel=tight[list(piv)]
    det=sp.Matrix(A[sel]).det()
    assert len(sel)==21 and det%3==0 and det!=0
    print("control",sum(n),"exhaustive C(1)",lr(l,m,n),"minor rows",sel.tolist(),"det",det,flush=True)

# Search over integral s=RY using order literals. The highest slack bucket
# has no upper bound. Opposite-pair balance is imposed using order literals
# for a common integral difference. Truncation only relaxes the problem.
start=time.monotonic()
S=Solver(name="g4")
top=0
def var():
    global top
    top+=1
    return top
def clause(*c):
    S.add_clause([int(x) for x in c])
def unary(first,last):
    u={k:var() for k in range(first,last+1)}
    for k in range(first+1,last+1):
        clause(-u[k],u[k-1])
    return u
cap=5
bits=[[var() for _ in range(3)] for j in I]
T=[var() for _ in E]
s=[unary(0,cap) for _ in E]  # minimum -1
for d in bits:
    clause(*d)
    for a,b in itertools.combinations(d,2):
        clause(-a,-b)
for k in (1,2):
    clause(*[d[k] for d in bits])
for i,ts in enumerate(terms):
    for vals in itertools.product(range(3),repeat=len(ts)):
        neg=[-bits[j][v] for (j,c),v in zip(ts,vals)]
        ar=sum(c*v for (j,c),v in zip(ts,vals))
        low=-(ar//3)
        if low>=0:
            clause(*neg,s[i][low])
        if ar%3:
            clause(*neg,-T[i])
        else:
            clause(*neg,-T[i],-s[i][low+1])
            clause(*neg,T[i],s[i][low+1])
for i,j in I:
    e=[E.index(tuple(sorted(((i,j),(i+a,j+b))))) for a,b in D]
    q=unary(-cap,cap)
    for a,b in ((e[0],e[3]),(e[4],e[1]),(e[2],e[5])):
        for t in range(-1,cap+1):
            for v,lit in q.items():
                # q>=v and s_b>=t imply s_a>=t+v.
                if t+v>=0:
                    clause(-lit,*([-s[b][t]] if t>=0 else []),s[a][min(cap,t+v)])
                # q<v and s_a>=t imply s_b>=t-v+1.
                if t-v+1>=0:
                    clause(lit,*([-s[a][t]] if t>=0 else []),s[b][min(cap,t-v+1)])
enc=CardEnc.atleast(T,bound=21,top_id=top,encoding=EncType.totalizer)
S.append_formula(enc.clauses)
top=enc.nv

seen=set()
def rcut(idx):
    k=tuple(sorted(map(int,idx)))
    if k not in seen:
        seen.add(k)
        clause(*[T[i] for i in k])
for k in (1,2,3):
    for js in itertools.combinations(range(21),k):
        if k>1 and any(not any(np.any(A[:,j]*A[:,l]) for l in js if l!=j) for j in js):
            continue
        for tail in itertools.product((-1,1),repeat=k-1):
            rcut(np.flatnonzero(A[:,js]@np.array((1,)+tail)))
P=2147483647
def rankcheck(tt):
    B={}
    for i in tt:
        x=list(map(int,A[i]))
        for j in range(21):
            if x[j]:
                if j not in B:
                    f=pow(x[j],-1,P)
                    B[j]=[(f*y)%P for y in x]
                    break
                x=[(y-x[j]*z)%P for y,z in zip(x,B[j])]
    if len(B)==21:
        return True
    for f in set(range(21))-B.keys():
        w=[int(j==f) for j in range(21)]
        for j in sorted(B,reverse=True):
            w[j]=-sum(x*y for x,y in zip(B[j],w))%P
        rcut(np.flatnonzero(A@np.array(w,dtype=np.int64)%P))
    return False

# Another SAT instance finds exact offsets in [-1,2]^21. Each quartet gives
# a reusable cut in the master problem. All hits are checked in integers.
W=Solver(name="g4")
wt=0
def wvar():
    global wt
    wt+=1
    return wt
X=[[wvar() for _ in range(4)] for j in I]
for x in X:
    W.add_clause(x)
    for a,b in itertools.combinations(x,2):
        W.add_clause([-a,-b])
g=[[wvar() for _ in range(cap+2)] for i in E]
for i,ts in enumerate(terms):
    for vs in itertools.product(range(-1,3),repeat=len(ts)):
        need=-sum(c*v for (j,c),v in zip(ts,vs))
        if need>cap:
            # Just omit this offset at this row; pruning in the witness
            # finder can never create a false four-hive certificate.
            W.add_clause([-X[j][v+1] for (j,c),v in zip(ts,vs)])
        elif need>=0:
            W.add_clause([g[i][need]]+[-X[j][v+1] for (j,c),v in zip(ts,vs)])
def witnesses(L):
    blk=wvar()
    ass=[blk]+[-g[i][v+1] for i,v in enumerate(L) if v<cap]
    # One false guard excludes every larger requirement by monotonicity.
    out=[]
    while len(out)<8 and W.solve(assumptions=ass):
        pos=set(W.get_model())
        x=[next(v-1 for v,z in enumerate(d) if z in pos) for d in X]
        assert min(L+A@x)>=0
        out.append(x)
        W.add_clause([-blk]+[-d[v+1] for d,v in zip(X,x)])
    W.add_clause([-blk])
    return out
for gi in g:
    for j in range(1,len(gi)):
        W.add_clause([-gi[j],gi[j-1]])
cuts4=set()
calls=[0,0,0]
def check(ass,sec):
    end=time.monotonic()+sec
    while True:
        t=end-time.monotonic()
        if t<=0:
            return "TIME"
        clock=threading.Timer(t,S.interrupt)
        clock.start()
        try:
            ok=S.solve_limited(assumptions=ass,expect_interrupt=True)
        finally:
            clock.cancel()
            clock.join()
            S.clear_interrupt()
        if ok is not True:
            return "CLOSED" if ok is False else "TIME"
        calls[0]+=1
        pos=set(S.get_model())
        tt=[i for i,z in enumerate(T) if z in pos]
        if not rankcheck(tt):
            calls[1]+=1
            continue
        L=np.array([sum(v in pos for v in u.values())-1 for u in s])
        xs=witnesses(L)
        if len(xs)<4:
            print("unresolved relaxation; NOT a feasible-boundary certificate",
                  "r",[next(k for k in range(3) if d[k] in pos) for d in bits],
                  "slack lower bounds",L.tolist(),"box hits",len(xs),flush=True)
            return "RELAXATION"
        calls[2]+=1
        for subset in itertools.combinations(xs,4):
            h=np.max(-np.array(subset)@A.T,axis=0)
            assert np.all(L>=h)
            cut=tuple(-s[i][int(v)] for i,v in enumerate(h) if v>=0)
            if cut not in cuts4:
                cuts4.add(cut)
                clause(*cut)
        if len(cuts4)>210000:
            return "CUT BUDGET"

# Close the two exact orbit representatives left open at support four,
# then remove the individual color assignments and then the support bound.
for support,twos in ((2496,2368),(4992,4736)):
    ass=[d[(1+int(twos>>j&1)) if support>>j&1 else 0] for j,d in enumerate(bits)]
    print("residual k=4",support,twos,check(ass,35),"models/rank/four",calls,
          "rank/offset cuts",len(seen),len(cuts4),flush=True)
for support in (2496,4992):
    ass=[(-1 if support>>j&1 else 1)*d[0] for j,d in enumerate(bits)]
    print("all colors on support",support,check(ass,15),"models/rank/four",calls,flush=True)
remaining=225-(time.monotonic()-start)
if remaining>2:
    print("unrestricted",check([],remaining),"models/rank/four",calls,
          "rank/offset cuts",len(seen),len(cuts4),flush=True)
```
