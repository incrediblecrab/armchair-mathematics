```python
from itertools import product, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from math import gcd, lcm
from time import monotonic
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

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

@lru_cache(None)
def grid(d,mode):
    if mode==1:
        V=np.array(list(product((0,1),repeat=d))[1:],dtype=np.int16)
        return np.vstack((V,-V))
    return np.array([v for v in product((-1,0,1),repeat=d) if any(v)],dtype=np.int16)

def check(q,d):
    u=close(q)
    if hits(u)!=H: return "strict impossible"
    B=kernel(u)
    if B.shape[1]!=d: return "dimension mismatch"
    A=D@B
    assert max(np.max(abs(A)),np.max(abs(B)))*d<30000
    # Bundle IDENTICAL rows for exact move thresholds. Bundle proportional
    # rows separately for the tangent-cone test.
    groups={}
    for i,row in enumerate(A):
        if np.any(row): groups.setdefault(tuple(map(int,row)),[]).append(i)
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
    level=[[conjunction([lit(i,k) for i in groups[v]]) for v in N] for k in (1,2)]
    prim={}
    for i,v in enumerate(N):
        g=gcd(*v)
        prim.setdefault(tuple(x//g for x in v),[]).append(i)
    norm=list(prim)
    pos=[conjunction([level[0][j] for j in prim[v]]) for v in norm]
    nsupport=[sum(1<<i for j in prim[v] for i in groups[N[j]]) for v in norm]
    incid=[hits(z) for z in nsupport]
    rem=0
    for f in incid: rem|=f
    # Every puzzle telescopes to the boundary. Its nonzero projected rows
    # therefore have a positive dependence. At a full-dimensional fiber,
    # for SOME direction in it, ALL parallel copies have positive slack.
    # This is stronger than merely asking for one positive puzzle rhombus.
    radix=16*max(abs(x) for v in norm for x in v)+1
    keys=[sum(x*radix**j for j,x in enumerate(v)) for v in norm]
    ids={key:i for i,key in enumerate(keys)}
    def circuit(js):
        nonlocal rem
        cls.append([pos[i] for i in js])
        mask=H
        for i in js: mask&=incid[i]
        rem&=~mask
    for i,x in enumerate(keys):
        j=ids.get(-x,-1)
        if j>i: circuit((i,j))
    for i,x in enumerate(keys):
        for j in range(i):
            for value in (x+keys[j],2*x+keys[j],x+2*keys[j]):
                k=ids.get(-value,-1)
                if k>i: circuit((j,i,k))
    while rem:
        j=(rem&-rem).bit_length()-1
        mask=horn[j]
        circuit([i for i,z in enumerate(nsupport) if z&mask])
    def lib(mode):
        V=grid(d,mode)
        Y=-(V@T.T)
        good=Y.max(axis=1)<=2
        V,Y=V[good],Y[good]
        Z=V@B.astype(np.int16).T
        neg=Z[np.arange(len(Z)),np.argmax(Z!=0,axis=1)]<0
        order=np.argsort(np.sum(Y>0,axis=1)+np.sum(Y==2,axis=1),kind="stable")
        return Y[order],neg[order]
    def forbid(y):
        return [-level[int(y[i])-1][i] for i in np.flatnonzero(y>0)]
    Y,neg=lib(1)
    flags=[]
    for j in range(min(len(Y),240)):
        c=forbid(Y[j])
        if not neg[j]:
            top+=1
            c.append(top)
            flags.append(top)
        cls.append(c)
    if len(flags)>2: cls.extend(CardEnc.atmost(flags,bound=2,top_id=top,encoding=EncType.seqcounter).clauses)
    mode=1
    with Solver(name='g4',bootstrap_with=base+cls) as sol:
        for it in range(450):
            sol.conf_budget(18000)
            res=sol.solve_limited()
            if res is None: return "solver budget"
            if not res: return "excluded"
            md=np.array(sol.get_model())
            s=(md[np.array(level[0])-1]>0).astype(np.int16)+(md[np.array(level[1])-1]>0)
            for attempt in range(2):
                avail=np.flatnonzero((Y<=s).all(axis=1))
                down=avail[neg[avail]]
                if len(down):
                    for j in down[:30]: sol.add_clause(forbid(Y[j]))
                    diag["lex refinements"]+=1
                    break
                if len(avail)>=3:
                    for j in range(2,min(len(avail),16)):
                        sol.add_clause(forbid(np.maximum(np.maximum(Y[avail[0]],Y[avail[1]]),Y[avail[j]])))
                    diag["four-hive refinements"]+=1
                    break
                if mode==2 or d>9:
                    return "finite move library survives"
                Y,neg=lib(2)
                mode=2
                diag["ternary expansions"]+=1
        return "iteration budget"

def cost(m):
    b=[0]+[j+1 for j in bits(m)]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(b,b[1:]))
C=list(map(cost,range(128)))
rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
ps=[p for p in combinations_with_replacement(range(128),3) if p<=tuple(sorted(rev[m] for m in p))]
prior8=[0,6,7,8,11,12,17,45,46,49,50,51,52,54,55,59,60,61,62,63,64,71,76,79,86,87,91,115,122,208,209,210,211]
for d in (7,8,9):
    pats=[p for p in ps if 21-sum(C[m] for m in p)==d]
    order=range(7) if d==7 else prior8+list(range(2102,len(pats))) if d==8 else range(len(pats))
    stats,diag=Counter(),Counter()
    residual=[]
    last=None
    for no in order:
        if monotonic()-start>258: break
        last=no
        p=pats[no]
        status=check(p,d)
        if status not in ("excluded","strict impossible") and len(set(p))==3:
            status=check((p[0],p[2],p[1]),d)
        stats[status]+=1
        if status not in ("strict impossible","excluded"): residual.append((no,p,status))
        if sum(stats.values())%1500==0:
            print("dimension",d,"last index",no,dict(stats),"seconds",round(monotonic()-start,1),flush=True)
    print("Dimension",d,"tested",sum(stats.values()),"last index",last,"results",dict(stats),
          "refinements",dict(diag),"residuals",residual[:65],"seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>258: break
```
