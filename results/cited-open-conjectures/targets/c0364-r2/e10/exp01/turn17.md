```python
from itertools import product, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from time import monotonic
from math import gcd,lcm
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType

start=monotonic()
P=[(i,j) for j in range(9) for i in range(9-j)]
ix={p:k for k,p in enumerate(P)}
inner=[k for k,(i,j) in enumerate(P) if i*j*(8-i-j)]
dirs=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
edges,R=[],[]
for k,(i,j) in enumerate(P):
    S=[ix.get((i+x,j+y)) for x,y in dirs]
    for a in range(3):
        q,u,v=S[a],S[a-1],S[a+1]
        if None not in (q,u,v):
            row=np.zeros(45,dtype=np.int64)
            row[[k,q]],row[[u,v]]=1,-1
            R.append(row)
            edges.append((P[k],P[q]))
R=np.array(R)
D=R[:,inner]
ALL=(1<<84)-1
ei={frozenset(e):k for k,e in enumerate(edges)}
def edge(p,q): return ei[frozenset((p,q))]
def rot(p,s):
    i,j=p
    for _ in range(s): i,j=8-i-j,i
    return i,j
def bits(x):
    while x:
        a=x&-x
        yield a.bit_length()-1
        x-=a
def pack(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")

tiles=((0,0,0),(1,1,1),(0,1,2),(1,2,0),(2,0,1))
@lru_cache(None)
def strips(j,b):
    ans=[]
    def walk(i,l0,top,last,m):
        for bot,d,l in tiles:
            if bot!=b[i]: continue
            if i==0:
                if l==2: continue
                ext,left=(),l
            else:
                ext=next(((t,) for a,t,c in tiles if a==l and c==last),None)
                if ext is None: continue
                left=l0
            h=m
            if bot==2: h|=1<<edge((i,j),(i+1,j))
            if l==2: h|=1<<edge((i,j),(i,j+1))
            if d==2:
                if i+1==len(b): continue
                h|=1<<edge((i+1,j),(i,j+1))
            if i+1==len(b): ans.append((top+ext,left,d,h))
            else: walk(i+1,left,top+ext,d,h)
    walk(0,0,(),None,0)
    return ans
puzzles={}
def fill(bot,j,b,left,right,m):
    if not b:
        key=bot,right,left
        old=puzzles.get(key)
        puzzles[key]=(1,m) if old is None else (old[0]+1,old[1])
        return
    for top,l,r,dm in strips(j,b):
        assert not m&dm
        fill(bot,j+1,top,left|(l<<(7-j)),right|(r<<j),m|dm)
for bot in range(256):
    fill(bot,0,tuple((bot>>i)&1 for i in range(8)),0,0,0)
horn=[]
for b,(cnt,m) in puzzles.items():
    if cnt!=1 or not m: continue
    w=np.zeros(45,dtype=np.int64)
    for s,bb in enumerate(b):
        for j in bits(bb):
            w[ix[rot((j,0),s)]]-=1
            w[ix[rot((j+1,0),s)]]+=1
    assert np.array_equal(R[list(bits(m))].sum(axis=0),w)
    horn.append(m)
horn.sort(key=int.bit_count)
assert len(horn)==8499
H=(1<<len(horn))-1
inc=[0]*84
for j,m in enumerate(horn):
    for i in bits(m): inc[i]|=1<<j
look=[]
for s in range(0,84,8):
    a=[0]
    for v in inc[s:s+8]: a += [x|v for x in a]
    look.append(a)
def hits(u):
    v=0
    for a in look:
        v|=a[u&255]
        u>>=8
    return v

def lit(i,h): return 1+int(i)+(h-1)*84
base=[[-lit(i,2),lit(i,1)] for i in range(84)]
stars=[]
for k in inner:
    i,j=P[k]
    sp=[edge((i,j),(i+x,j+y)) for x,y in dirs]
    stars.append((sum(1<<l for l in sp),[sum(1<<sp[i] for i in c) for c in
                  ((0,3),(1,4),(2,5),(0,2,4),(1,3,5))]))
    for a,b,c,d in ((0,5,2,3),(2,1,4,5),(4,3,0,1)):
        z=tuple(sp[x] for x in (a,b,c,d))
        assert np.array_equal(R[z[0]]+R[z[1]],R[z[2]]+R[z[3]])
        for a,b,c,d in (z,(z[2],z[3],z[0],z[1])):
            for x,y in product(range(3),repeat=2):
                lo=([-lit(a,x)] if x else [])+([-lit(b,y)] if y else [])
                for t in range(max(1,x+y-1),min(2,x+y)+1):
                    base.append(lo+[lit(c,t),lit(d,x+y+1-t)])
walls=[[sum(1<<l for l,e in enumerate(edges) if rot((j,0),s) in e)
        for j in range(1,8)] for s in range(3)]
absent=[[sum(t for j,t in enumerate(ws) if not m>>j&1) for m in range(128)] for ws in walls]
def close(q):
    u=ALL&~(absent[0][q[0]]|absent[1][q[1]]|absent[2][q[2]])
    while True:
        orig=u
        for st,cs in stars:
            v=u&st
            if v!=st and v:
                t=0
                for c in cs:
                    if c&v==c: t|=c
                u&=~(v^t)
        if orig==u: return u
@lru_cache(maxsize=256)
def kernel(u):
    eq=D[list(bits(ALL^u))].copy()
    B=np.eye(21,dtype=np.int64)
    while eq.size and np.any(eq):
        rr,cc=np.where(abs(eq)==1)
        if not len(rr):
            import sympy as sy
            ns=sy.Matrix(eq.tolist()).nullspace()
            C=np.array([[int(v[i]*lcm(*(int(x.q) for x in v))) for i in range(len(v))] for v in ns],dtype=np.int64)
            B=B@C.T
            break
        i,j=int(rr[0]),int(cc[0])
        r=eq[i]*eq[i,j]
        keep=np.arange(eq.shape[1])!=j
        B=B[:,keep]-B[:,j,None]*r[None,keep]
        eq=eq[:,keep]-eq[:,j,None]*r[None,keep]
        assert max(abs(eq).max(initial=0),abs(B).max(initial=0))<10000
    assert not np.any(D[list(bits(ALL^u))]@B)
    return B

# A separate oracle finds actual physical ternary moves. Its search space
# and master cuts do not depend on the displacement dimension.
def g0(i): return 169+int(i)
def g1(i): return 190+int(i)
def off(i,v):
    return [g0(i)] if v==-1 else [-g1(i)] if v==1 else [-g0(i),g1(i)]
mc=[[-g1(i),g0(i)] for i in range(21)]
mc.append([l for i in range(21) for l in (-g0(i),g1(i))])
for i in range(21):
    mc.append([-211,-g1(i)]+[l for j in range(i) for l in (-g0(j),g1(j))])
for j,row in enumerate(D):
    ids=np.flatnonzero(row)
    for vs in product((-1,0,1),repeat=len(ids)):
        h=-sum(int(row[i])*v for i,v in zip(ids,vs))
        if h>0: mc.append([l for i,v in zip(ids,vs) for l in off(i,v)]+([lit(j,h)] if h<=2 else []))
ms=None
calls=0
def oracle(s):
    global ms,calls
    if calls%128==0:
        if ms is not None: ms.delete()
        ms=Solver(name="g4",bootstrap_with=mc)
        ms.set_phases([v for i in range(21) for v in (g0(i),-g1(i))])
    calls+=1
    tag=212+calls%128
    ass=[tag]+[lit(i,k) if s[i]>=k else -lit(i,k) for k in (1,2) for i in range(84)]
    try:
        for down in (True,False):
            ys=[]
            for _ in range(8):
                if not ms.solve(assumptions=ass+([211] if down else [])): break
                md=ms.get_model()
                z=tuple(int(md[g0(i)-1]>0)+int(md[g1(i)-1]>0)-1 for i in range(21))
                y=-(D@np.array(z))
                assert any(z) and np.all(y<=s) and (not down or next(x for x in z if x)<0)
                ys.append(y)
                ms.add_clause([-tag]+[l for i,v in enumerate(z) for l in off(i,v)])
            if ys:
                return ys if down else [np.maximum(np.maximum(ys[0],ys[1]),y) for y in ys[2:]]
        return []
    finally: ms.add_clause([-tag])

# Subset sums by doubling rather than repeated matrix multiplication.
def sums(T,ternary):
    maxrow=np.abs(T).sum(axis=0).max()
    assert maxrow<127
    Y=np.zeros((1,T.shape[1]),dtype=np.int8)
    for r in T.astype(np.int8):
        Y=np.concatenate((Y,Y+r,Y-r)) if ternary else np.concatenate((Y,Y+r))
    return Y[1:] if ternary else np.concatenate((Y[1:],-Y[1:]))
def check(q,d):
    u=close(q)
    if hits(u)!=H: return "strict impossible"
    B=kernel(u)
    if B.shape[1]!=d: return "dimension mismatch"
    A=D@B
    groups={}
    for i,r in enumerate(A):
        if np.any(r): groups.setdefault(tuple(map(int,r)),[]).append(i)
    N=tuple(groups)
    T=np.array(N,dtype=np.int16)
    cls=[[-lit(i,1)] for i in bits(ALL^u)]
    cls += [[lit(i,1) for i in bits(walls[s][j]&u)] for s,m in enumerate(q) for j in bits(m)]
    top=168
    def conjunction(ls):
        nonlocal top
        if len(ls)==1: return ls[0]
        top+=1
        for f in ls: cls.append([-top,f])
        cls.append([top]+[-f for f in ls])
        return top
    level=np.array([[conjunction([lit(i,k) for i in groups[v]]) for v in N] for k in (1,2)])
    pr={}
    for i,v in enumerate(N):
        g=gcd(*v)
        pr.setdefault(tuple(x//g for x in v),[]).append(i)
    norm=list(pr)
    pos=[conjunction([int(level[0,j]) for j in pr[v]]) for v in norm]
    nsup=[sum(1<<i for j in pr[v] for i in groups[N[j]]) for v in norm]
    incid=[hits(z) for z in nsup]
    rem=0
    for h in incid: rem|=h
    fixed=H^rem
    # Retain Horn strictness also on puzzles ALL of whose rows are fixed.
    while fixed:
        j=(fixed&-fixed).bit_length()-1
        m=horn[j]&u
        js=list(bits(m))
        cls.append([lit(i,1) for i in js])
        h=H
        for i in js: h&=inc[i]
        fixed&=~h
    radix=16*max(abs(x) for v in norm for x in v)+1
    keys=[sum(x*radix**j for j,x in enumerate(v)) for v in norm]
    ids={x:i for i,x in enumerate(keys)}
    def circ(js):
        nonlocal rem
        cls.append([pos[i] for i in js])
        h=H
        for i in js: h&=incid[i]
        rem&=~h
    for i,x in enumerate(keys):
        j=ids.get(-x,-1)
        if j>i: circ((i,j))
        for j in range(i):
            y=keys[j]
            for a in (x+y,2*x+y,x+2*y):
                k=ids.get(-a,-1)
                if k>i: circ((i,j,k))
    while rem:
        j=(rem&-rem).bit_length()-1
        circ([i for i,z in enumerate(nsup) if z&horn[j]])
    def forbidden(y):
        js=np.flatnonzero(y>0)
        return (-level[y[js]-1,js]).tolist()
    def lib(ternary):
        allrows=np.concatenate((-T,B.astype(np.int16)),axis=0)
        val=sums(allrows.T,ternary)
        Y=val[:,:len(T)]
        ok=Y.max(axis=1)<=2
        Y=Y[ok]
        Z=val[ok,len(T):]
        down=Z[np.arange(len(Z)),np.argmax(Z!=0,axis=1)]<0
        order=np.argsort(np.sum(Y>0,axis=1)+np.sum(Y==2,axis=1),kind="stable")
        Y=Y[order]
        return Y,pack(down[order]),[pack(v>0) for v in Y.T],[pack(v>=2) for v in Y.T]
    Y,down,one,two=lib(False)
    flags=[]
    for j in range(min(len(Y),380)):
        c=forbidden(Y[j])
        if not down>>j&1:
            top+=1
            c.append(top)
            flags.append(top)
        cls.append(c)
    if len(flags)>2: cls.extend(CardEnc.atmost(flags,bound=2,top_id=top,encoding=EncType.seqcounter).clauses)
    expanded=False
    with Solver(name='g4',bootstrap_with=base+cls) as sol:
        for it in range(400):
            sol.conf_budget(18000)
            res=sol.solve_limited()
            if res is None: return "solver budget"
            if not res: return "excluded"
            md=np.array(sol.get_model())
            s=(md[level[0]-1]>0).astype(np.int8)+(md[level[1]-1]>0)
            while True:
                av=(1<<len(Y))-1
                for j in np.flatnonzero(s==0): av&=~one[j]
                for j in np.flatnonzero(s==1): av&=~two[j]
                smaller=av&down
                if smaller:
                    for k,j in enumerate(bits(smaller)):
                        sol.add_clause(forbidden(Y[j]))
                        if k==23: break
                    break
                if av.bit_count()>=3:
                    itv=bits(av)
                    f=np.maximum(Y[next(itv)],Y[next(itv)])
                    for k,j in enumerate(itv):
                        sol.add_clause(forbidden(np.maximum(f,Y[j])))
                        if k==11: break
                    break
                if not expanded and d<=10:
                    Y,down,one,two=lib(True)
                    expanded=True
                    diag["expanded"]+=1
                    continue
                raw=(md[:84]>0).astype(np.int8)+(md[84:168]>0)
                ys=oracle(raw)
                if not ys: return "two finite move libraries survive"
                for y in ys:
                    sol.add_clause([-(i+1) for i in bits(pack(y>0)|(pack(y>=2)<<84))])
                diag["physical refinements"]+=1
                break
        return "iteration budget"

def cost(m):
    b=[0]+[j+1 for j in bits(m)]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(b,b[1:]))
C=list(map(cost,range(128)))
rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
ps=[p for p in combinations_with_replacement(range(128),3) if p<=tuple(sorted(rev[m] for m in p))]
for d in (9,10):
    pats=[p for p in ps if 21-sum(C[m] for m in p)==d]
    order=range(1742 if d==9 else 8,len(pats))
    stat,diag=Counter(),Counter()
    residual=[]
    last=None
    for no in order:
        if monotonic()-start>267: break
        last=no
        p=pats[no]
        status=check(p,d)
        if status not in ("excluded","strict impossible") and len(set(p))==3:
            status=check((p[0],p[2],p[1]),d)
        stat[status]+=1
        if status not in ("excluded","strict impossible"): residual.append((no,p,status))
        if sum(stat.values())%1500==0:
            print("dimension",d,"last index",no,dict(stat),"seconds",round(monotonic()-start,1),flush=True)
    print("Dimension",d,"tested",sum(stat.values()),"last index",last,"results",dict(stat),
          "refinements",dict(diag),"residuals",residual[:50],"seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>267: break
if ms is not None: ms.delete()
```
