```python
from itertools import product, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType

start=monotonic()
P=[(i,j) for j in range(9) for i in range(9-j)]
ix={p:k for k,p in enumerate(P)}
inside=[k for k,(i,j) in enumerate(P) if i*j*(8-i-j)]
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
D=R[:,inside]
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
def missed(u):
    v=H
    for a in look:
        v&=~a[u&255]
        u>>=8
    return v
@lru_cache(maxsize=2048)
def local_horn(u):
    count=[H,0,0,0,0]
    for i in bits(u):
        m=inc[i]
        for j in range(4,0,-1): count[j]^=(count[j]^count[j-1])&m
        count[0]&=~m
    if count[0]: return None
    rem=H
    small=[]
    for group in count[1:]:
        g=group&rem
        while g:
            j=(g&-g).bit_length()-1
            c=horn[j]&u
            v=H
            for i in bits(c): v&=inc[i]
            small.append(c)
            g&=~v
            rem&=~v
    return small,rem

def lit(i,h): return 1+int(i)+(h-1)*84
base=[[-lit(i,2),lit(i,1)] for i in range(84)]
stars=[]
for k in inside:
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
@lru_cache(maxsize=512)
def kernel(u):
    eq=D[list(bits(ALL^u))].copy()
    B=np.eye(21,dtype=np.int64)
    while eq.size and np.any(eq):
        rr,cc=np.where(abs(eq)==1)
        if not len(rr):
            import sympy as sy
            from math import lcm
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

@lru_cache(None)
def grid(d):
    return np.array(list(product((0,1),repeat=d))[1:],dtype=np.int16)
def demand(y):
    assert 0<max(y)<=2
    return [-(i+1) for i in bits(pack(y>0)|(pack(y>=2)<<84))]
def ge0(i): return 169+int(i)
def ge1(i): return 190+int(i)
def off(i,v):
    return [ge0(i)] if v==-1 else [-ge1(i)] if v==1 else [-ge0(i),ge1(i)]
mc=[[-ge1(i),ge0(i)] for i in range(21)]
mc.append([l for i in range(21) for l in (-ge0(i),ge1(i))])
neg=211
for i in range(21):
    mc.append([-neg,-ge1(i)]+[l for j in range(i) for l in (-ge0(j),ge1(j))])
for j,row in enumerate(D):
    ids=np.flatnonzero(row)
    for vals in product((-1,0,1),repeat=len(ids)):
        h=-sum(int(row[i])*v for i,v in zip(ids,vals))
        if h>0: mc.append([l for i,v in zip(ids,vals) for l in off(i,v)]+([lit(j,h)] if h<=2 else []))
ms=None
calls=0
def separate(s):
    global ms,calls
    if calls%128==0:
        if ms is not None: ms.delete()
        ms=Solver(name="g4",bootstrap_with=mc)
        ms.set_phases([v for i in range(21) for v in (ge0(i),-ge1(i))])
    calls+=1
    tag=212+calls%128
    ass=[tag]+[lit(i,k) if s[i]>=k else -lit(i,k) for k in (1,2) for i in range(84)]
    ys=[]
    try:
        for down in (True,False):
            for _ in range(8):
                if not ms.solve(assumptions=ass+([neg] if down else [])): break
                m=ms.get_model()
                z=tuple(int(m[ge0(i)-1]>0)+int(m[ge1(i)-1]>0)-1 for i in range(21))
                y=-(D@np.array(z))
                assert np.all(y<=s) and any(z) and (not down or next(v for v in z if v)<0)
                ys.append(y)
                ms.add_clause([-tag]+[l for i,v in enumerate(z) for l in off(i,v)])
            if ys: return [demand(y) for y in ys] if down else [demand(np.maximum(np.maximum(ys[0],ys[1]),y)) for y in ys[2:]] if len(ys)>=3 else []
        return []
    finally: ms.add_clause([-tag])

def check(p,u):
    hx=local_horn(u)
    if hx is None: return "strict impossible"
    short,rem=hx
    B=kernel(u)
    cls=[[-lit(i,1)] for i in bits(ALL^u)]+[[lit(i,1) for i in bits(t)] for t in short]
    cls += [[lit(i,1) for i in bits(walls[s][j]&u)] for s,m in enumerate(p) for j in bits(m)]
    flags=[]
    if B.shape[1]<=11:
        Z=grid(B.shape[1])@B.T
        Z=Z[np.max(abs(Z),axis=1)<=1]
        Y=Z@D.T
        assert np.all(np.any(Z!=0,axis=1))
        for z,y in zip(Z,Y):
            first=z[np.flatnonzero(z)[0]]
            for sign in (-1,1):
                dem=-sign*y
                if max(dem)>2: continue
                cl=demand(dem)
                if first*sign>0:
                    f=169+len(flags)
                    flags.append(f)
                    cl.append(f)
                cls.append(cl)
    if len(flags)>2: cls.extend(CardEnc.atmost(flags,bound=2,top_id=168+len(flags),encoding=EncType.seqcounter).clauses)
    with Solver(name='g4',bootstrap_with=base+cls) as sol:
        for it in range(250):
            sol.conf_budget(18000)
            res=sol.solve_limited()
            if res is None: return "solver budget"
            if not res: return "excluded"
            val=np.array(sol.get_model()[:168])>0
            fails=missed(pack(val[:84]))&rem
            if fails:
                for _ in range(15):
                    if not fails: break
                    j=(fails&-fails).bit_length()-1
                    m=horn[j]&u
                    sol.add_clause([lit(i,1) for i in bits(m)])
                    v=H
                    for i in bits(m): v&=inc[i]
                    rem&=~v
                    fails&=~v
                diag["Horn refinements"]+=1
                continue
            s=val[:84].astype(np.int64)+val[84:168]
            cs=separate(s)
            if not cs: return "relaxation survives"
            for c in cs: sol.add_clause(c)
            diag["move refinements"]+=1
        return "iteration budget"

def cost(m):
    b=[0]+[j+1 for j in bits(m)]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(b,b[1:]))
C=list(map(cost,range(128)))
rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
ps=[p for p in combinations_with_replacement(range(128),3) if p<=tuple(sorted(rev[m] for m in p))]
extra=[]
for p in ps:
    if sum(C[m] for m in p)!=20: continue
    u=close(p)
    if missed(u): continue
    B=kernel(u)
    if B.shape[1]!=2: continue
    A=D@B
    V=np.array(list(product(range(-5,6),repeat=2)))
    good=V[np.min(V@A.T,axis=1)>=-1]
    moves=good[np.any(good,axis=1)]
    extra.append((p,len(moves),moves[:3].tolist()))
print("Nominal-one, actual-two cross-check: (masks, certified nonzero moves at any interior integer anchor, first three basis coordinates):",extra,flush=True)
for d in (7,8):
    pats=[p for p in ps if 21-sum(C[m] for m in p)==d]
    # Check the tail first, which the previous strong dimension-seven run did not visit.
    order=list(range(8190,len(pats)))+list(range(8190)) if d==7 else list(range(len(pats)))
    stats,diag=Counter(),Counter()
    residual=[]
    for n,no in enumerate(order):
        if monotonic()-start>257: break
        p=pats[no]
        status=check(p,close(p))
        if status not in ("excluded","strict impossible") and len(set(p))==3:
            q=(p[0],p[2],p[1])
            status=check(q,close(q))
        stats[status]+=1
        if status not in ("excluded","strict impossible"): residual.append((no,p,status))
        if (n+1)%1000==0:
            print("stratum",d,"attempts",n+1,"last index",no,dict(stats),"seconds",round(monotonic()-start,1),flush=True)
    print("stratum",d,"tested",sum(stats.values()),"/",len(pats),"last index",no,"outcomes",dict(stats),
          "refinements",dict(diag),"residuals",residual[:80],flush=True)
    if monotonic()-start>257: break
if ms is not None: ms.delete()
```
