```python
import itertools, time, math, hashlib, json, zlib, base64
from collections import Counter
from fractions import Fraction
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog
from sympy.polys.matrices import DomainMatrix
from pysat.solvers import Solver

start = time.monotonic()
V = [(i,j) for i in range(8) for j in range(8-i)]
I = [p for p in V if min(*p,7-sum(p))>0]
R = []
for a,b in [((1,0),(0,1)),((0,1),(-1,1)),((-1,1),(-1,0))]:
    for i,j in V:
        x=(i+a[0],j+a[1]); y=(i+b[0],j+b[1]); z=(x[0]+b[0],x[1]+b[1])
        if all(v in V for v in (x,y,z)): R.append((x,y,(i,j),z))
F=np.array([[int(v==x)+int(v==y)-int(v==p)-int(v==z) for v in V]
            for x,y,p,z in R],np.int8)
D=F[:,[V.index(p) for p in I]]
N=32767
B=((np.arange(1,N+1)[:,None]>>np.arange(15))&1).astype(np.int8)
DB=B@D.T
moves=np.concatenate((DB,-DB))
powers=np.uint64(1)<<np.arange(63,dtype=np.uint64)
def mask(a): return int(powers[a].sum(dtype=np.uint64))
def ix(m):
    while m:
        b=m&-m; yield b.bit_length()-1; m-=b
n1=(moves<0).astype(np.uint64)@powers
n2=(moves<-1).astype(np.uint64)@powers
perms=[]
for pi in itertools.permutations(range(3)):
    def coord(p):
        t=(*p,7-sum(p)); return (t[pi[0]],t[pi[1]])
    perms.append([I.index(coord(p)) for p in I])
def orbit(m): return {sum(1<<p[i] for i in ix(m)) for p in perms}

def fourth(m):
    u=DB[m-1]; z=mask(u==0); clauses=set()
    for sign in (0,1,-1):
        s=np.abs(u)+sign*u
        bad1=np.uint64(mask((u!=0)&(s==0)))
        bad2=np.uint64(mask((u==0)|((u!=0)&(s<2))))
        sel=((n1&bad1)==0)&((n2&bad2)==0)
        if sign<=0: sel[m-1]=False
        if sign>=0: sel[N+m-1]=False
        cs=np.unique(n1[sel]&np.uint64(z))
        if len(cs) and cs[0]==0: return [0]
        clauses.update(map(int,cs))
    minimal=[]
    for c in sorted(clauses,key=lambda t:(t.bit_count(),t)):
        if not any((c&v)==v for v in minimal): minimal.append(c)
    return minimal

def integral(x):
    fs=[Fraction(float(v)).limit_denominator(10000) for v in x]
    d=math.lcm(*(t.denominator for t in fs))
    return np.array([int(t*d) for t in fs],dtype=object)
@lru_cache(maxsize=16384)
def check(z):
    ids=list(ix(z))
    if not ids: return 0
    a=D[ids].astype(int); k=len(ids)
    lp=linprog(np.r_[np.zeros(15),-np.ones(k)],A_ub=np.c_[-a,np.eye(k)],
               b_ub=np.zeros(k),bounds=[(None,None)]*15+[(0,1)]*k,method="highs")
    assert lp.success
    v=integral(lp.x[:15]); av=a@v
    assert min(av)>=0
    js=np.flatnonzero(av==0)
    if len(js)<13 or DomainMatrix.from_list_sympy(len(js),15,a[js].tolist()).rank()<13:
        return 0
    y=integral(-lp.ineqlin.marginals)
    assert min(y)>=0 and not any(y@a)
    supp=np.flatnonzero(y>0)
    assert DomainMatrix.from_list_sympy(len(supp),15,a[supp].tolist()).rank()>=13
    return sum(1<<ids[j] for j in supp)

def run(m,limit=120):
    c=fourth(m)
    if c==[0]: return "immediate",[],None
    with Solver(name='g4',bootstrap_with=[[r+1 for r in ix(t)] for t in c]) as sol:
        sol.add_clause([63,-63]); sol.set_phases(list(range(-63,0)))
        cuts=[]
        for _ in range(limit):
            if not sol.solve(): return "UNSAT",cuts,None
            zz=sum(1<<(l-1) for l in sol.get_model() if l>0)&mask(DB[m-1]==0)
            t=check(zz)
            if t==0: return "survives",cuts,zz
            cuts.append(t); sol.add_clause([-r-1 for r in ix(t)])
        return "limit",cuts,None

seen=set(); reps=[]
for m in range(1,N+1):
    if m not in seen: reps.append(m); seen.update(orbit(m))
assert len(reps)==5727
# Spread independent jobs over chord sizes rather than exhausting small masks first.
reps.sort(key=lambda m:(hashlib.sha256(str(m).encode()).digest(),m))
stats=Counter(); weighted=Counter(); examples=[]; replay=[]; pending=[]
for j,m in enumerate(reps):
    if time.monotonic()-start>232: break
    status,cuts,zz=run(m)
    stats[status]+=1; weighted[status]+=len(orbit(m))
    if status=="UNSAT": replay.append([m,cuts])
    if status=="survives": examples.append([m,zz])
    if status=="limit": pending.append(m)
else: j=len(reps)
print("processed",sum(stats.values()),"/",len(reps),"orbit counts",dict(stats),
      "raw counts",dict(weighted),"seconds",round(time.monotonic()-start,1))
print("first abstract survivors (U mask, tight A mask; not actual hives)",examples[:18])
print("iteration limits",pending[:30],"face checks",check.cache_info())
print("UNSAT replay: regenerate fourth(m); each stored t adds [-r-1 for r in ix(t)];",
      "verify check(t)!=0 for each t. Compressed JSON [m,[t,...]]:")
payload=zlib.compress(json.dumps(replay,separators=(',',':')).encode(),9)
if len(payload)<=12000:
    print(base64.b64encode(payload).decode())
else:
    print("regenerate deterministically with run(m); compressed bytes",len(payload),
          "sha256",hashlib.sha256(payload).hexdigest(),
          "first replay",replay[:1])
```
