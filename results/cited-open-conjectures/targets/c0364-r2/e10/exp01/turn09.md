```python
from itertools import product, permutations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np
from pysat.solvers import Solver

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
            edges.append((k,q))
R=np.array(R)
D=R[:,inside]
ALL=(1<<84)-1
ei={frozenset((P[i],P[j])):k for k,(i,j) in enumerate(edges)}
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
hm=(1<<64)-1
H0=np.array([m&hm for m in horn],dtype=np.uint64)
H1=np.array([m>>64 for m in horn],dtype=np.uint64)
def missed(s):
    return np.flatnonzero(((H0&np.uint64(s&hm))==0)&((H1&np.uint64(s>>64))==0))

stars,eq=[],[]
for k in inside:
    i,j=P[k]
    sp=[edge((i,j),(i+x,j+y)) for x,y in dirs]
    stars.append((sum(1<<l for l in sp),[sum(1<<sp[i] for i in c) for c in
                  ((0,3),(1,4),(2,5),(0,2,4),(1,3,5))]))
    for a,b,c,d in ((0,5,2,3),(2,1,4,5),(4,3,0,1)):
        z=tuple(sp[x] for x in (a,b,c,d))
        assert np.array_equal(R[z[0]]+R[z[1]],R[z[2]]+R[z[3]])
        eq.append(z)
walls=[[sum(1<<l for l,e in enumerate(edges) if ix[rot((j,0),s)] in e)
        for j in range(1,8)] for s in range(3)]
absent=[[sum(w for j,w in enumerate(ws) if not m>>j&1) for m in range(128)]
        for ws in walls]
def close(q):
    u=ALL&~(absent[0][q[0]]|absent[1][q[1]]|absent[2][q[2]])
    while True:
        orig=u
        for st,cs in stars:
            v=u&st
            if v==st or not v: continue
            t=0
            for c in cs:
                if c&v==c: t|=c
            u&=~(v^t)
        if orig==u: return u
def egcd(a,b):
    if not b: return abs(a),1 if a>0 else -1,0
    g,x,y=egcd(b,a%b)
    return g,y,x-(a//b)*y
@lru_cache(maxsize=256)
def basis(u):
    rr=list(bits(ALL^u))
    E=D[rr].copy()
    B=np.eye(21,dtype=np.int64)
    while E.size and np.any(E):
        row,col=np.where(abs(E)==1)
        if len(row):
            i,j=int(row[0]),int(col[0])
            r=E[i]*E[i,j]
            keep=np.arange(E.shape[1])!=j
            B=B[:,keep]-B[:,j,None]*r[None,keep]
            E=E[:,keep]-E[:,j,None]*r[None,keep]
        else:
            i=int(np.where(np.any(E!=0,axis=1))[0][0])
            nz=np.flatnonzero(E[i])
            j=int(nz[0])
            for t in nz[1:]:
                a,b=int(E[i,j]),int(E[i,t])
                g,x,y=egcd(a,b)
                U=np.array([[x,-b//g],[y,a//g]],dtype=np.int64)
                assert a*x+b*y==g
                for M in (E,B): M[:,[j,t]]=M[:,[j,t]]@U
            assert np.count_nonzero(E[i])==1
            E=np.delete(E,j,axis=1)
            B=np.delete(B,j,axis=1)
        assert max(abs(E).max(initial=0),abs(B).max(initial=0))<10000
    assert not np.any(D[rr]@B)
    return B

# A hypothetical three-point fiber has a lexicographically first integer
# hive. No nonzero lex-decreasing displacement is feasible there. Each such
# move therefore gives a single global threshold cut, without needing a triple.
def lit(i,h): return 1+int(i)+(h-1)*84
def gap(i): return 169+i
base=[[-lit(i,2),lit(i,1)] for i in range(84)]
for a,b,c,d in eq:
    for a,b,c,d in ((a,b,c,d),(c,d,a,b)):
        for x,y in product(range(3),repeat=2):
            lo=([-lit(a,x)] if x else [])+([-lit(b,y)] if y else [])
            for k in range(max(1,x+y-1),min(2,x+y)+1):
                base.append(lo+[lit(c,k),lit(d,x+y+1-k)])
for s,j in product(range(3),range(7)):
    a,b=[lit(i,1) for i in bits(walls[s][j])]
    f=gap(s*7+j)
    base.extend(([-f,a,b],[-a,f],[-b,f]))

@lru_cache(maxsize=16)
def grid(d):
    if d<=8:
        V=np.array(list(product((-1,0,1),repeat=d)),dtype=np.int16)
        return V[np.any(V,axis=1)]
    from itertools import combinations
    rows=[]
    for k in range(1,4):
        for cols in combinations(range(d),k):
            for vals in product((-1,1),repeat=k):
                row=np.zeros(d,dtype=np.int16)
                row[list(cols)]=vals
                rows.append(row)
    return np.array(rows)
def library(B):
    A=D@B
    assert max(abs(A).max(),abs(B).max())*B.shape[1]<30000
    V=grid(B.shape[1])
    Z=V@B.astype(np.int16).T
    Y=-(V@A.astype(np.int16).T)
    ok=np.max(Y,axis=1)<=2
    Z,Y=Z[ok],Y[ok]
    neg=Z[np.arange(len(Z)),np.argmax(Z!=0,axis=1)]<0
    order=np.argsort(np.sum(Y>0,axis=1)+2*np.sum(Y==2,axis=1),kind="stable")
    return Z[order],Y[order].astype(np.int8),neg[order]

class Trial:
    def __init__(self):
        self.sol=Solver(name="g4",bootstrap_with=base)
        self.top=189
        self.prev=None
        self.inst=set()
        self.horn=set()
    def move(self,z,y,neg):
        key=z.tobytes()
        if key in self.inst: return
        assert np.array_equal(y,-(D@z)) and neg==(z[np.flatnonzero(z)[0]]<0)
        self.inst.add(key)
        req=[-lit(i,int(y[i])) for i in np.flatnonzero(y>0)]
        assert req
        if neg: self.sol.add_clause(req)
        else:
            f,a,b=self.top+1,self.top+2,self.top+3
            self.top+=3
            self.sol.add_clause([f]+req)
            self.sol.add_clause([-f,a])
            if self.prev:
                x,y=self.prev
                for cl in ([-x,a],[-y,b],[-x,-f,b],[-y,-f]): self.sol.add_clause(cl)
            self.prev=(a,b)
    def check(self,q,u):
        # The zero assumptions and their logical consequences are confined to
        # this solve. All Horn clauses and lex/three-move cuts are global.
        fail=missed(u)
        if len(fail): return "Horn strict impossible"
        ass=[-lit(i,1) for i in bits(ALL^u)]+[gap(7*s+j) for s,m in enumerate(q) for j in bits(m)]
        B=basis(u)
        Z,Y,neg=library(B)
        for i in range(min(len(Y),36)): self.move(Z[i],Y[i],neg[i])
        for it in range(80):
            self.sol.conf_budget(1800)
            res=self.sol.solve_limited(assumptions=ass)
            if res is None: return "solver budget"
            if not res: return "excluded"
            model=np.array(self.sol.get_model()[:168])>0
            sp=pack(model[:84])
            jj=missed(sp)
            if len(jj):
                # Prefer short clauses after the forced zeros are removed.
                if len(jj)>14:
                    jj=sorted(jj,key=lambda j:(horn[j]&u).bit_count())[:14]
                for j in jj:
                    assert j not in self.horn
                    self.horn.add(j)
                    self.sol.add_clause([lit(i,1) for i in bits(horn[j])])
                diag["Horn refinements"]+=1
                continue
            s=model[:84].astype(np.int8)+model[84:168]
            avail=np.flatnonzero((Y<=s).all(axis=1))
            if len(avail)<3 and not np.any(neg[avail]): return "relaxation survives"
            prev=len(self.inst)
            for i in avail[:24]: self.move(Z[i],Y[i],neg[i])
            if len(self.inst)==prev:
                for i in avail: self.move(Z[i],Y[i],neg[i])
            assert len(self.inst)>prev
            diag["move refinements"]+=1
        return "iteration budget"

def cost(m):
    b=[0]+[j+1 for j in bits(m)]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(b,b[1:]))
C=list(map(cost,range(128)))
rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
patterns=[p for p in combinations_with_replacement(range(128),3) if p<=tuple(sorted(rev[m] for m in p))]
for d in (6,7,8):
    pats=[p for p in patterns if 21-sum(C[m] for m in p)==d]
    stats,diag=Counter(),Counter()
    residual=[]
    trial=Trial()
    for no,p in enumerate(pats):
        if monotonic()-start>252: break
        if no and no%160==0:
            trial.sol.delete()
            trial=Trial()
        qs=[p] if len(set(p))<3 else [p,(p[0],p[2],p[1])]
        for q in qs:
            status=trial.check(q,close(q))
            if status in ("excluded","Horn strict impossible"): break
        stats[status]+=1
        if status not in ("excluded","Horn strict impossible"): residual.append(p)
        if (no+1)%2000==0:
            print("dimension stratum",d,"prefix",no+1,dict(stats),"seconds",round(monotonic()-start,1),flush=True)
    trial.sol.delete()
    print("stratum",d,"lex prefix",sum(stats.values()),"/",len(pats),"counts",dict(stats),
          "refinements",dict(diag),"first unresolved",residual[:20],flush=True)
    if monotonic()-start>252: break
```
