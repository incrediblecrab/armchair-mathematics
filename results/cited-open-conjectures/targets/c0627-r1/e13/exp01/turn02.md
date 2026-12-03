```python
import ctypes
import functools
import itertools as it
import math
import os
import shutil
import subprocess
import tempfile
import time

import networkx as nx
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

start = time.monotonic()
rng = np.random.default_rng(814897)
A = np.array([[0,0,0],[0,1,1],[1,0,1],[1,1,0],[1,1,1]])
B = np.array([[(s >> i) & 1 for i in range(5)] for s in range(32)])
sz = B.sum(1)
def comp(n,d):
    if d == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for z in comp(n-i,d-1):
                yield (i,)+z

@functools.lru_cache(None)
def margins(q):
    v = []
    for t in range(q):
        b = np.array([(-t)%q,t,t,t,(-2*t)%q])
        for z in comp((6*q-int(b.sum()))//q,5):
            v.append(b+q*np.array(z))
    v = np.array(v)
    assert np.all(v.sum(1)==6*q) and not np.any((v@A)%q)
    return v, v@B.T

def pairs(h,q):
    v,s = margins(q)
    ri = np.flatnonzero(np.all(v<=h.sum(1),axis=1))
    ci = np.flatnonzero(np.all(v<=h.sum(0),axis=1))
    hj = h@B.T
    out = []
    for i in ri:
        cap = np.minimum(v[i,:,None],hj).sum(0)
        out.extend((int(i),int(j)) for j in ci[np.all(s[ci]<=cap,axis=1)])
    return out

def profile(h,q,p):
    r,c = margins(q)[0][list(p)]
    G = nx.DiGraph()
    for i in range(5):
        G.add_edge(10,i,capacity=int(r[i]))
        G.add_edge(5+i,11,capacity=int(c[i]))
        for j in range(5):
            G.add_edge(i,5+j,capacity=int(h[i,j]))
    f,d = nx.maximum_flow(G,10,11)
    x = np.array([[d[i][5+j] for j in range(5)] for i in range(5)])
    assert f==x.sum()==6*q and np.all((0<=x)&(x<=h))
    assert np.all(x.sum(1)==r) and np.all(x.sum(0)==c)
    return x.tolist(),math.prod(math.comb(int(a),int(b)) for a,b in zip(h.flat,x.flat))

v,sub = margins(8)
assert len(v)==595
work = tempfile.TemporaryDirectory()
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if cc:
    src = r'''
#include <algorithm>
#include <cstdint>
#include <cstring>
static int V[595][5];
static uint64_t ok[32][49][10];
extern "C" void init(const int *v,const int *s) {
    std::memcpy(V,v,sizeof(V));
    for(int m=0;m<32;m++)for(int i=0;i<595;i++)
        for(int t=s[32*i+m];t<=48;t++)ok[m][t][i/64]|=uint64_t(1)<<(i%64);
}
extern "C" int countp(const int *h) {
    int a[5][32]={}, rs[5]={},cs[5]={};
    for(int i=0;i<5;i++){
        for(int m=1;m<32;m++)a[i][m]=a[i][m&(m-1)]+h[5*i+__builtin_ctz(m)];
        rs[i]=a[i][31];
        for(int j=0;j<5;j++)cs[j]+=h[5*i+j];
    }
    uint64_t c[10],r[10];
    for(int k=0;k<10;k++){
        c[k]=r[k]=~uint64_t(0);
        for(int j=0;j<5;j++){
            c[k]&=ok[1<<j][cs[j]][k];r[k]&=ok[1<<j][rs[j]][k];
        }
    }
    int ans=0;
    for(int k=0;k<10;k++)for(uint64_t x=r[k];x;x&=x-1){
        int i=64*k+__builtin_ctzll(x);
        uint64_t f[10];std::memcpy(f,c,sizeof(f));
        for(int m=1;m<31;m++){
            int t=0;for(int u=0;u<5;u++)t+=std::min(V[i][u],a[u][m]);
            if(t==48)continue;
            for(int j=0;j<10;j++)f[j]&=ok[m][t][j];
        }
        for(auto y:f)ans+=__builtin_popcountll(y);
    }
    return ans;
}
'''
    path = os.path.join(work.name,"count.so")
    cp = subprocess.run([cc,"-O3","-std=c++11","-shared","-fPIC","-x","c++","-","-o",path],
                        input=src,text=True,capture_output=True)
    if cp.returncode:
        print("compiler unavailable for fast scoring:",cp.stderr[:300],flush=True)
        cc = None
if cc:
    lib = ctypes.CDLL(path)
    ptr = np.ctypeslib.ndpointer(np.int32,flags="C_CONTIGUOUS")
    lib.init.argtypes=[ptr,ptr]
    lib.init.restype=None
    lib.countp.argtypes=[ptr]
    lib.countp.restype=ctypes.c_int
    lib.init(v.astype(np.int32),sub.astype(np.int32))
    def score(h):
        return lib.countp(h)
else:
    def score(h):
        return len(pairs(h.reshape(5,5),8))

seed = np.array([[0,0,0,1,0],[0,0,1,0,5],[0,7,7,4,7],[7,7,7,2,0],[7,7,6,6,0]],np.int32).ravel()
assert score(seed)==len(pairs(seed.reshape(5,5),8))==61
best = seed.copy()
bestn = 61
probes = 0
elite = [(61,seed.copy())]
def descend(h,seconds,rounds):
    global best,bestn,probes
    h=h.copy()
    n=score(h)
    local=h.copy()
    low=n
    deadline=time.monotonic()+seconds
    for s in range(rounds):
        if not (s&63) and time.monotonic()>deadline:
            break
        z=h.copy()
        typ=rng.integers(10)
        if typ<7:
            i,j=rng.integers(25,size=2)
            if typ==0:
                z[i],z[j]=int(z[j]),int(z[i])
            else:
                lim=min(int(z[i]),7-int(z[j]))
                if not lim or i==j:
                    continue
                d=1 if typ<4 else (lim if typ<6 else rng.integers(1,lim+1))
                z[i]-=d
                z[j]+=d
        elif typ<9:
            i,j=rng.choice(5,2,replace=False)
            a,b=rng.choice(5,2,replace=False)
            u,w=5*i+a,5*j+b
            y,t=5*i+b,5*j+a
            lim=min(int(z[u]),int(z[w]),7-int(z[y]),7-int(z[t]))
            if not lim:
                continue
            d=1 if typ==7 else lim
            z[u]-=d;z[w]-=d;z[y]+=d;z[t]+=d
        else:
            # Exchanging two whole rows or columns, including exceptional labels,
            # preserves the instance domain but need not preserve its score.
            a,b=rng.choice(5,2,replace=False)
            mat=z.reshape(5,5)
            if rng.integers(2):
                mat[[a,b]]=mat[[b,a]]
            else:
                mat[:,[a,b]]=mat[:,[b,a]]
        m=score(z)
        probes+=1
        if m<low:
            low,local=m,z.copy()
        if m<bestn:
            assert m==len(pairs(z.reshape(5,5),8))
            bestn,best=m,z.copy()
            print("new minimum",m,"probe",probes,"h",best.reshape(5,5).tolist(),flush=True)
            if not m:
                break
        temp=.012+.22*(1-s/rounds)**2
        if m<=n or rng.random()<math.exp((math.log1p(n)-math.log1p(m))/temp):
            h,n=z,m
    if not any(np.array_equal(local,k) for _,k in elite):
        elite.append((low,local))
        elite.sort(key=lambda t:t[0])
        del elite[12:]

# First obtain difficult unrestricted instances; then use their *whole* feasible
# pair sets to seed the symbolic solver. Local score is never a proof of absence.
for run in range(2000):
    if time.monotonic()-start>85 or not bestn:
        break
    if run%5==4:
        s=np.zeros(25,np.int32)
        order=rng.permutation(25)
        s[order[:11]]=7
        s[order[11]]=4
    else:
        s=elite[int(rng.integers(len(elite)))][1]
    descend(s,4,9000)

idx={tuple(r):i for i,r in enumerate(v)}
orbit=[sorted({idx[tuple(r[list((0,)+p+(4,))])] for p in it.permutations((1,2,3))}) for r in v]
pool=IDPool()
sat=Solver(name="g4")
cells=[[[pool.id() for k in range(7)] for j in range(5)] for i in range(5)]
for row in cells:
    for x in row:
        for a,b in zip(x,x[1:]):
            sat.add_clause([-b,a])
sat.append_formula(CardEnc.equals([a for row in cells for x in row for a in x],bound=81,
                                  vpool=pool,encoding=EncType.cardnetwrk).clauses)
def lex(a,b):
    p=None
    for x,y in zip(a,b):
        if x==y:
            continue
        g=[] if p is None else [-p]
        sat.add_clause(g+[-x,y])
        z=pool.id()
        sat.add_clause(g+[-x,z])
        sat.add_clause(g+[y,z])
        p=z
def flatten(mat):
    return [a for row in mat for x in row for a in x]
tr=list(zip(*cells))
for mat in (cells,tr):
    for i in (1,2):
        lex(flatten([mat[i]]),flatten([mat[i+1]]))
lex(flatten(cells),flatten(tr))

@functools.lru_cache(None)
def ge(I,J,t):
    rr=[i for i in range(5) if I>>i&1]
    cc=[j for j in range(5) if J>>j&1]
    if len(rr)==len(cc)==1:
        return cells[rr[0]][cc[0]][t-1]
    if len(rr)>1:
        m=sum(1<<i for i in rr[:len(rr)//2])
        P,Q=(m,J),(I^m,J)
    else:
        m=sum(1<<j for j in cc[:len(cc)//2])
        P,Q=(I,m),(I,J^m)
    u=7*P[0].bit_count()*P[1].bit_count()
    w=7*Q[0].bit_count()*Q[1].bit_count()
    z=pool.id()
    for a in range(max(0,t-w),min(u,t)+1):
        clause=[z]
        if a:
            clause.append(-ge(*P,a))
        if a<t:
            clause.append(-ge(*Q,t-a))
        sat.add_clause(clause)
    return z

area=sz[:,None]*sz[None,:]
floor=np.maximum(0,81-7*(25-area))
supp=(v>0)@(1<<np.arange(5))
inside=(np.arange(32)[None,:]&~supp[:,None])==0
outside=np.max(v[:,None,:]*(1-B[None,:,:]),axis=2)
seen=set()
nclauses=0
def learn(ps):
    global nclauses
    for i,j in ps:
        key=tuple(sorted((orbit[i][0],orbit[j][0])))
        if key in seen:
            continue
        seen.add(key)
        eq={(r,c) for r in orbit[i] for c in orbit[j]}
        eq|={(c,r) for r,c in list(eq)}
        for r,c in eq:
            k=sub[r,:,None]+sub[c,None,:]-49
            sel=(k>=floor)&(area>0)&inside[r,:,None]&inside[c,None,:]
            sel&=(outside[r,:,None]<7*sz[None,:])&(outside[c,None,:]<7*sz[:,None])
            I,J=np.nonzero(sel)
            assert np.all(k[I,J]<7*area[I,J])
            sat.add_clause([-ge(int(a),int(b),int(d)+1) for a,b,d in zip(I,J,k[I,J])])
            nclauses+=1

if bestn:
    learn(pairs(best.reshape(5,5),8))
models=0
status="time limit; not an exhaustive result"
while bestn and time.monotonic()-start<246:
    sat.conf_budget(1000)
    status0=sat.solve_limited()
    if status0 is None:
        if models%3==0:
            s=elite[int(rng.integers(len(elite)))][1]
            old=bestn
            descend(s,0.6,2200)
            if 0<bestn<old:
                learn(pairs(best.reshape(5,5),8))
        continue
    if not status0:
        status="UNSAT: complete unrestricted family"
        break
    model=set(sat.get_model())
    h=np.array([[sum(z in model for z in x) for x in row] for row in cells],np.int32)
    assert h.sum()==81 and np.all((0<=h)&(h<=7))
    ps=pairs(h,8)
    assert len(ps)==score(h)
    models+=1
    if len(ps)<bestn:
        bestn,best=len(ps),h.ravel().copy()
    if not ps:
        break
    assert all(tuple(sorted((orbit[r][0],orbit[c][0]))) not in seen for r,c in ps)
    learn(ps)
    old=bestn
    descend(h.ravel(),1.0,4800)
    if 0<bestn<old:
        learn(pairs(best.reshape(5,5),8))
    if models<=3 or models%10==0:
        print("SAT models",models,"orbits",len(seen),"pair clauses",nclauses,
              "last model pairs",len(ps),"elapsed",round(time.monotonic()-start,1),flush=True)

h=best.reshape(5,5)
ps=pairs(h,8)
print("status:",status if bestn else "avoiding h verified","local probes",probes,
      "symbolic models",models,"orbits",len(seen),"pair clauses",nclauses)
print("minimum feasible pairs",len(ps),"h =",h.tolist(),flush=True)
if ps:
    print("first margins",v[list(ps[0])].tolist(),"profile, indexed contribution",profile(h,8,ps[0]))
else:
    for omit in range(25):
        M=2*h+1
        M.flat[omit]-=1
        assert M.sum()==186 and M.max()<=15
        pp=pairs(M,16)
        print("omit",divmod(omit,5),"feasible pairs",len(pp),
              "profile, indexed contribution" if pp else "exact N96",
              profile(M,16,pp[0]) if pp else 0,flush=True)
sat.delete()
work.cleanup()
```
