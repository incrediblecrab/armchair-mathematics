```python
from pathlib import Path
src = r'''
import itertools as it
import time, math
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

n=6
P=[(x,y) for x in range(n+1) for y in range(n+1-x)]
I=[p for p in P if min(*p,n-sum(p))>0]
dirs=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def plus(a,b): return (a[0]+b[0],a[1]+b[1])
adj={p:{plus(p,d) for d in dirs}.intersection(P) for p in P}
edges=[]; rows=[]
for p in P:
    for q in sorted(adj[p]):
        opp=adj[p]&adj[q]
        if p<q and len(opp)==2:
            edges.append((p,q))
            rows.append([int(a==p or a==q)-int(a in opp) for a in P])
H=np.array(rows,dtype=np.int64)
D=H[:,[P.index(p) for p in I]]
m,k=D.shape
stars=[]
W=[]
for p in I:
    e=[edges.index(tuple(sorted((p,plus(p,d))))) for d in dirs]
    pairs=[(e[0],e[3]),(e[4],e[1]),(e[2],e[5])]
    stars.append(pairs)
    for a,b in pairs[1:]:
        w=np.zeros(m,dtype=np.int64)
        w[e[0]]+=1; w[e[3]]-=1; w[a]-=1; w[b]+=1
        W.append(w)
W=np.array(W)
assert not (W@H).any()
def ids(mask):
    while mask:
        a=mask&-mask
        yield a.bit_length()-1
        mask ^= a
def mask(indices): return sum(1<<int(i) for i in indices)
def integerize(x):
    for den in it.chain(range(1,65),(120,180,240,360,720,840,2520,5040)):
        yield np.rint(x*den).astype(np.int64)
def support(form):
    res=linprog(np.ones(m),A_eq=H.T,b_eq=form,bounds=(0,None),method="highs")
    if res.success:
        for den in range(1,121):
            x=np.rint(den*res.x).astype(np.int64)
            if min(x)>=0 and np.array_equal(x@H,den*form):
                return mask(np.flatnonzero(x))
    return None
def schub(S):
    return tuple(a-j for j,a in reversed(list(enumerate(S))))
def lr1(l,u,v):
    if any(a>b for a,b in zip(l,v)) or sum(l)+sum(u)!=sum(v): return False
    cells=[(i,j) for i in range(len(v)) for j in reversed(range(l[i],v[i]))]
    used=[0]*len(u); tab={}
    def rec(t):
        if t==len(cells): return 1
        i,j=cells[t]; cnt=0
        for a in range(tab.get((i-1,j),-1)+1,tab.get((i,j+1),len(u)-1)+1):
            if used[a]==u[a] or (a and used[a]==used[a-1]): continue
            tab[i,j]=a; used[a]+=1; cnt+=rec(t+1); used[a]-=1; del tab[i,j]
            if cnt>=2: break
        return cnt
    return rec(0)==1
d2=[sum((int(a)&1)<<j for j,a in enumerate(row)) for row in D]
def rank2(z):
    basis={}
    for i in ids(z):
        a=d2[i]
        while a:
            j=a.bit_length()
            if j not in basis:
                basis[j]=a; break
            a^=basis[j]
    return len(basis)
def closure(z):
    while True:
        old=z
        for pairs in stars:
            if any(z>>a&1 for a,b in pairs) and any(z>>b&1 for a,b in pairs):
                for a,b in pairs:
                    pair=1<<a|1<<b
                    if z&pair:z|=pair
        if z==old:return z
def dimcut(Z):
    A=D[Z]
    if not len(A): return None
    res=linprog(-np.ones(len(Z)),A_eq=A.T,b_eq=np.zeros(k),bounds=(0,1),method="highs")
    if res.success:
        for y in integerize(res.x):
            if min(y)<0 or np.any(y@A):continue
            J=Z[y>0]
            if rank2(mask(J))>=k-2:return J
    return None
def balancecut(r,cap):
    # Min(w*r') over the clipped box is w*r when w is nonnegative
    # on its unbounded coordinates. Every balanced r' has w*r'=0.
    top=r==cap
    res=linprog(-(W@r),A_ub=-W[:,top].T if top.any() else None,
                b_ub=np.zeros(top.sum()) if top.any() else None,
                bounds=[(-1,1)]*len(W),method="highs")
    if not res.success or res.fun>=-1e-8:return None
    for y in integerize(res.x):
        w=y@W
        margin=int(w@r)
        if margin<=0 or (w[top]<0).any():continue
        pos=[]; neg=[]
        for i in sorted(np.flatnonzero(w>0),key=lambda j:w[j]*r[j]):
            t=int(r[i]); dec=min(t,(margin-1)//int(w[i]))
            margin-=dec*int(w[i])
            if t>dec:pos.append((i,t-dec))
        for i in np.flatnonzero(w<0):
            t=int(r[i]); inc=min(cap-1-t,(margin-1)//int(-w[i]))
            margin-=inc*int(-w[i])
            neg.append((i,t+inc+1))
        assert margin>0
        return pos,neg
    return None

V=np.array(list(it.product((-1,0,1),repeat=k)),dtype=np.int8)
V=V[np.any(V,axis=1)]
Q=np.maximum(0,-(V@D.astype(np.int8).T))
isneg=V[np.arange(len(V)),np.argmax(V!=0,axis=1)]<0
def lexneg(v):return v[np.flatnonzero(v)[0]]<0
def localmoves(r):
    # Every partial sum is checked against the *original* inequalities.
    # A lex-negative move alone suffices at our canonical anchor.
    found=[]; seen={(0,)*k}
    todo=[np.zeros(k,dtype=np.int64)]
    while todo:
        v=todo.pop(0)
        slack=r+D@v
        for j in np.flatnonzero(np.all(Q<=slack,axis=1)):
            u=v+V[j]; t=tuple(u)
            if t in seen:continue
            assert np.all(r+D@u>=0)
            if lexneg(u):return [u]
            seen.add(t); found.append(u); todo.append(u)
            if len(found)==3:return found
    return found
last=np.array([0,0,4,0,0,0,4,1,0,0,4,3,4,1,3,0,0,0,4,3,0,0,1,3,3,0,1,0,2,3,3,3,0,0,1,3,0,0,2,4,2,2,2,0,0])
def audit():
    b=balancecut(last,4)
    f=localmoves(last)
    print("previous model: box inconsistency certificate (lower,upper literals)",b,
          "reachable nonzero moves",[v.tolist() for v in f],flush=True)

def setup(cap=6):
    pool=IDPool()
    sol=Solver(name="g4")
    def clause(*c):sol.add_clause([int(a) for a in c])
    T=[[0]+[pool.id() for _ in range(cap)] for i in range(m)]
    for row in T:
        for a,b in zip(row[1:],row[2:]):clause(-b,a)
    for pairs in stars:
        t={s:pool.id() for s in range(1-cap,cap+1)}
        for s in range(2-cap,cap+1):clause(-t[s],t[s-1])
        for a,b in pairs:
            for u in range(cap+1):
                for j in range(cap):
                    clause(*([-T[a][u]] if u else []),T[b][j+1],t[u-j])
                    clause(*([-T[b][u]] if u else []),T[a][j+1],-t[j-u+1])
    sides=[[(i,0) for i in range(n+1)],[(n-i,i) for i in range(n+1)],
           [(0,i) for i in range(n+1)]]
    E=np.eye(len(P),dtype=int)
    F=[np.diff(E[[P.index(p) for p in side]],axis=0) for side in sides]
    forms=0
    for r in range(1,n):
        S=list(it.combinations(range(n),r))
        for a,b,c in it.product(S,repeat=3):
            if not lr1(schub(a),schub(b),schub(c)):continue
            z=support(F[0][list(a)].sum(axis=0)+F[1][list(b)].sum(axis=0)-F[2][list(c)].sum(axis=0))
            if z is not None:clause(*(T[i][1] for i in ids(z)));forms+=1
    gaps=[support(X[i]-X[i+1]) for X in F for i in range(n-1)]
    G=[pool.id() for _ in gaps]
    for g,lit in zip(gaps,G):
        for i in ids(g):clause(-T[i][1],lit)
        clause(-lit,*(T[i][1] for i in ids(g)))
    # Canonical boundary zero-gap word under the six triangle symmetries.
    triples=[(x,y,n-x-y) for x,y in P]
    gappts=[s[i] for s in sides for i in range(1,n)]
    for perm in it.permutations(range(3)):
        if perm==(0,1,2):continue
        other=[]
        for p in gappts:
            b=triples[P.index(p)]
            other.append(G[gappts.index((b[perm[0]],b[perm[1]]))])
        pre=pool.id();clause(pre)
        for a,b in zip(G,other):
            if a==b:continue
            clause(-pre,-a,b)
            nxt=pool.id()
            clause(-pre,a,b,nxt);clause(-pre,-a,-b,nxt)
            pre=nxt
    bad=set(); ng=0
    for size in range(len(G)+1):
        for js in it.combinations(range(len(G)),size):
            M=mask(js)
            if any((M^(1<<j)) in bad for j in js):bad.add(M);continue
            z=0
            for j in js:z|=gaps[j]
            if rank2(closure(z))>=k-2:
                clause(*(G[j] for j in js));ng+=1;bad.add(M)
    minimal=[]
    for idx in np.argsort(Q.sum(axis=1),kind="stable"):
        if not isneg[idx]:continue
        s=sum(1<<(int(i)*cap+j) for i in np.flatnonzero(Q[idx]) for j in range(Q[idx,i]))
        if any((e&s)==e for e in minimal):continue
        minimal.append(s)
        clause(*(-T[i][int(Q[idx,i])] for i in np.flatnonzero(Q[idx])))
    guards=[]
    for idx in np.flatnonzero(~isneg & (Q.max(axis=1)<=1)):
        g=pool.id();guards.append(g)
        clause(g,*(-T[i][1] for i in np.flatnonzero(Q[idx])))
    for c in CardEnc.atmost(guards,2,vpool=pool).clauses:clause(*c)
    print("initial Horn/gap/lex/guard counts",forms,ng,len(minimal),len(guards),flush=True)
    return sol,T,G

def run(cap=6,seconds=185):
    sol,T,G=setup(cap);stats=Counter();start=time.monotonic()
    def clause(c):sol.add_clause([int(a) for a in c])
    for step in range(50000):
        sol.conf_budget(180000)
        ret=sol.solve_limited()
        if ret is not True:
            print("EXACT UNSAT" if ret is False else "conflict budget only",dict(stats),flush=True)
            return
        model=set(sol.get_model())
        r=np.array([sum(a in model for a in row[1:]) for row in T],dtype=np.int64)
        f=localmoves(r)
        if (len(f)==1 and lexneg(f[0])) or len(f)>=3:
            q=np.maximum(0,np.max([-D@v for v in f],axis=0))
            assert np.all(q<=r)
            clause(-T[i][q[i]] for i in np.flatnonzero(q))
            stats["lex" if len(f)==1 else "three moves"]+=1
        elif (b:=balancecut(r,cap)) is not None:
            pos,neg=b
            clause([-T[i][t] for i,t in pos]+[T[i][t] for i,t in neg])
            stats["balance"]+=1
        elif (cut:=dimcut(np.flatnonzero(r==0))) is not None:
            clause(T[i][1] for i in cut);stats["dimension"]+=1
        else:
            print("unresolved clipped box",cap,r.tolist(),"gap word",[int(g in model) for g in G],
                  "reachable moves",[v.tolist() for v in f],dict(stats),flush=True)
            return
        if time.monotonic()-start>seconds:
            print("time budget only",dict(stats),flush=True);return
if __name__=="__main__":
    audit();run()
'''
p=Path("ktt_anchor_rank6_v4.py")
if p.exists():
    assert p.read_text()==src
else:
    with p.open("x") as f: f.write(src)
exec(compile(src,str(p),"exec"))
```
