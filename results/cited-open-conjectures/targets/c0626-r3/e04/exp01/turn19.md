```python
from itertools import product, permutations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from math import comb, factorial, prod
import ctypes, os, shutil, subprocess, tempfile, time
import numpy as np
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Cadical195

# Same explicit labels as turn 18. First exhaust nine-full-cell cores and
# their 13 remaining terms; then target entire 13-cell supports, with NO
# prescribed full cells. Both use a master over all allowed multiplicities.
start=time.monotonic()
def margins(k):
    opts=[(a,b) for a in range(46) for b in range(a%9,46-a,9)]
    @lru_cache(None)
    def rec(k,n):
        if not k: return [()] if n==0 else []
        return [(a,b)+v for a,b in opts if a+b<=n for v in rec(k-1,n-a-b)]
    return np.array(sorted(rec(k,45),key=lambda p:sum(i*i for i in p)),dtype=np.int16)
R,C=margins(2),margins(3)
I=np.array([[(m>>j)&1 for j in range(4)] for m in range(1,16)],dtype=np.int16)
J=np.array([[(m>>j)&1 for j in range(6)] for m in range(1,64)],dtype=np.int16)
RR,CC=R@I.T,C@J.T
def np_hit(x):
    rs=np.flatnonzero((R<=x.sum(1)).all(1))
    cap=I@x
    for j in np.flatnonzero((C<=x.sum(0)).all(1)):
        a=np.flatnonzero((RR[rs]<=np.minimum(cap,C[j]).sum(1)).all(1))
        if len(a): return int(rs[a[0]])*len(C)+int(j)
    return -1

# Accelerate precisely the same 14 proper-row-subset tests. Column
# capacities enforce the full-row cut. Cross-check against numpy below.
hit=np_hit
compiler=shutil.which("c++") or shutil.which("g++")
tmp=tempfile.TemporaryDirectory()
if compiler:
    src=r'''
#include <algorithm>
#include <cstdint>
#include <cstring>
using U=uint64_t;
static U rowok[15][46][4],colok[6][33][128];
static short col[8192][6];
static int nc,nw;
extern "C" int init(int nr,int n,const short*r,const short*c){
 if(nr>256||n>8192)return 0;
 nc=n; nw=(n+63)/64;
 for(int i=0;i<nr;i++)for(int m=1;m<15;m++){
   int s=0;for(int z=0;z<4;z++)if(m>>z&1)s+=r[4*i+z];
   for(int h=s;h<=45;h++)rowok[m][h][i/64]|=U(1)<<(i%64);
 }
 for(int j=0;j<n;j++)for(int z=0;z<6;z++){
   int v=col[j][z]=c[6*j+z];
   for(int h=v;h<=32;h++)colok[z][h][j/64]|=U(1)<<(j%64);
 } return 1;
}
extern "C" int solve(const short*x){
 int cap[16][6]={},rt[4]={}; U base[4];
 for(int m=1;m<16;m++){int z=__builtin_ctz(m);
   for(int j=0;j<6;j++)cap[m][j]=cap[m&(m-1)][j]+x[z*6+j];}
 for(int z=0;z<4;z++)for(int j=0;j<6;j++)rt[z]+=x[z*6+j];
 for(int w=0;w<4;w++){
   base[w]=~U(0);for(int z=0;z<4;z++)base[w]&=rowok[1<<z][std::min(45,rt[z])][w];}
 if(!(base[0]|base[1]|base[2]|base[3]))return -1;
 for(int w=0;w<nw;w++){U cand=~U(0);
   for(int j=0;j<6;j++)cand&=colok[j][cap[15][j]][w];
   while(cand){int b=__builtin_ctzll(cand),j=w*64+b;cand&=cand-1;
     U v[4];memcpy(v,base,sizeof(v));
     for(int m=1;m<15;m++){int lim=0;
       for(int k=0;k<6;k++)lim+=std::min(cap[m][k],int(col[j][k]));
       for(int a=0;a<4;a++)v[a]&=rowok[m][lim][a];
       if(!(v[0]|v[1]|v[2]|v[3]))break;}
     for(int a=0;a<4;a++)if(v[a])return (64*a+__builtin_ctzll(v[a]))*nc+j;
   }
 }return -1;
}'''
    path=os.path.join(tmp.name,"oracle.so")
    p=subprocess.run([compiler,"-O3","-std=c++11","-shared","-fPIC","-x","c++","-","-o",path],
                     input=src,text=True,capture_output=True)
    if p.returncode==0:
        dll=ctypes.CDLL(path)
        ptr=ctypes.c_void_p
        dll.init.argtypes=[ctypes.c_int,ctypes.c_int,ptr,ptr]
        dll.solve.argtypes=[ptr]
        assert dll.init(len(R),len(C),R.ctypes.data,C.ctypes.data)
        def hit(x):
            assert x.dtype==np.int16 and x.flags.c_contiguous
            return dll.solve(x.ctypes.data)
    else:
        print("using numpy cut oracle:",p.stderr[:120],flush=True)

rp=[p for p in permutations(range(4)) if p[0]//2==p[1]//2 and p[2]//2==p[3]//2]
maps=[[sum(1<<p[i] for i in range(4) if m>>i&1) for m in range(16)] for p in rp]
types=list(combinations_with_replacement(range(16),2))
weight=[a.bit_count()+b.bit_count() for a,b in types]
images=[[tuple(sorted((f[a],f[b]))) for a,b in types] for f in maps]
def orbits(n):
    out=Counter()
    for ix in combinations_with_replacement(range(len(types)),3):
        if sum(weight[k] for k in ix)!=n: continue
        key=min(tuple(sorted(f[k] for k in ix)) for f in images)
        out[key]+=6//prod(factorial(s) for s in Counter(ix).values())*prod(
            1+(types[k][0]!=types[k][1]) for k in ix)
    assert sum(out.values())==comb(24,n)
    return out

@lru_cache(None)
def comp(s,c):
    if not c: return ((),) if s==0 else ()
    return tuple((v,)+w for v in range(max(0,s-sum(c[1:])),min(s,c[0])+1)
                 for w in comp(s-v,c[1:]))
def trace(x,r,c):
    opts=[comp(int(c[j]),tuple(map(int,x[:,j]))) for j in range(6)]
    @lru_cache(None)
    def dp(j,rem):
        if j==6: return () if not any(rem) else None
        for v in opts[j]:
            if all(a<=b for a,b in zip(v,rem)):
                tail=dp(j+1,tuple(b-a for a,b in zip(v,rem)))
                if tail is not None: return (v,)+tail
        return None
    y=np.array(dp(0,tuple(map(int,r)))).T
    assert (y<=x).all() and (y.sum(0)==c).all() and (y.sum(1)==r).all()
    return y
def indexed(x):
    P=(1<<31)-1
    assert (1<<64)*P>comb(85,45)
    res=[]
    for typ,mod in ((np.uint64,None),(np.uint32,P)):
        f=np.zeros((46,9,9,9,9,9),dtype=typ); f[(0,)*6]=1
        used=0
        for i,j in product(range(4),range(6)):
            for _ in range(int(x[i,j])):
                top=min(45,used+1)
                f[1:top+1]+=np.roll(f[:top],(1-2*(i%2),1-2*(j%2)),axis=(1+i//2,3+j//2))
                if mod: f[1:top+1]%=mod
                used+=1
        res.append(int(f[(45,0,0,0,0,0)]))
    a,b=res
    return a+(1<<64)*(((b-a)*pow(1<<64,-1,P))%P)

stats=Counter()
def certify(base,upper,due):
    if hit(base)>=0: return "core"
    cells=list(zip(*np.where(upper>base)))
    goal=85-int(base.sum())
    # If one position already produces a hit at t extra terms, every miss
    # has <=t-1 there. These necessary bounds often prove infeasibility.
    for i,j in cells:
        l=int(base[i,j]); u=int(upper[i,j])
        base[i,j]=u
        if hit(base)>=0:
            while l<u:
                mid=(l+u)//2; base[i,j]=mid
                if hit(base)>=0: u=mid
                else: l=mid+1
            upper[i,j]=l-1
        base[i,j]=8 if goal==13 and (i,j) not in cells else (0 if goal==13 else 1)
    assert goal==85-int(base.sum()) and (upper>=base).all()
    if upper.sum()<85: return "single-cell bounds"
    cells=list(zip(*np.where(upper>base)))
    pool=IDPool()
    bits=[tuple(pool.id() for _ in range(int(upper[i,j]-base[i,j]))) for i,j in cells]
    flags=np.zeros((4,6),dtype=int)
    for k,(i,j) in enumerate(cells): flags[i,j]=1<<k
    rect=I@flags@J.T
    low=I@base@J.T; top=I@upper@J.T
    minrect=np.maximum(low,85-int(upper.sum())+top)
    with Cadical195() as sat:
        for bs in bits:
            sat.append_formula([[-v,u] for u,v in zip(bs,bs[1:])])
        flat=[v for bs in bits for v in bs]
        # Encoding the smaller of the total surplus and total deficit
        # makes fixed positive support substantially cheaper.
        n=goal
        if len(flat)-goal<goal: flat=[-v for v in flat]; n=len(flat)-goal
        sat.append_formula(CardEnc.equals(flat,n,vpool=pool,encoding=EncType.seqcounter).clauses)
        @lru_cache(None)
        def unary(m):
            ls=[z for k,b in enumerate(bits) if m>>k&1 for z in b]
            if len(ls)==1: return ls
            with ITotalizer(lits=ls,ubound=len(ls)-1,top_id=pool.top) as obj:
                pool.top=obj.top_id
                sat.append_formula(obj.cnf.clauses)
                return tuple(obj.rhs)
        while time.monotonic()<due:
            sat.conf_budget(1800)
            ans=sat.solve_limited()
            if ans is None: continue
            if not ans: return "master UNSAT"
            model=set(sat.get_model())
            x=base.copy()
            for (i,j),bs in zip(cells,bits): x[i,j]+=sum(v in model for v in bs)
            assert x.sum()==85
            w=hit(x)
            if w<0:
                assert np_hit(x)<0
                n=indexed(x); assert n==0
                print("COUNTEREXAMPLE for explicit antipodal basis labels",x.tolist(),"indexed N45",n,flush=True)
                return "counterexample"
            a,b=divmod(w,len(C)); need=RR[a,:,None]+CC[b]-45
            if stats["learned"]==0:
                y=trace(x,R[a],C[b])
                print("first master table",x.tolist(),"selection",y.tolist(),flush=True)
            assert (I@x@J.T>=need).all()
            active=need>minrect
            d={}
            for m,h in zip(rect[active],(need-low-1)[active]):
                m,h=int(m),int(h)
                d[m]=max(d.get(m,-1),h)
            # If A is a subset of B and hA>=hB, then a failure at B
            # implies failure at A; discard the redundant alternative.
            opts=[]
            for m,h in sorted(d.items(),key=lambda z:z[0].bit_count()):
                if not any((s&m)==s and k>=h for s,k in opts): opts.append((m,h))
            sat.add_clause([-unary(m)[h] for m,h in opts])
            stats["learned"]+=1
    return "budget"

rng=np.random.default_rng(19)
for z in range(80):
    x=rng.integers(0,9,size=(4,6),dtype=np.int16)
    if z%2==0: x[x<4]=0
    assert (hit(x)>=0)==(np_hit(x)>=0)
def phase(n,deadline):
    atlas=orbits(n)
    counts,classes=Counter(),Counter()
    for key,mult in sorted(atlas.items(),key=lambda kv:(-kv[1],kv[0])):
        now=time.monotonic()
        if now>=deadline: break
        cols=sum(key,())
        mask=np.array([[(m>>i)&1 for m in cols] for i in range(4)],dtype=np.int16)
        if n==9:
            base=8*mask; upper=7+mask
        else:
            base=mask.copy(); upper=8*mask
        z=certify(base,upper,min(deadline,now+(1.1 if n==9 else .65)))
        counts[z]+=mult; classes[z]+=1
        if z=="counterexample": break
    cert=sum(v for k,v in counts.items() if k not in ("budget","counterexample"))
    per=(sum((-1)**j*comb(15,j)*comb(27-8*j,14) for j in range(2)) if n==9 else
         sum((-1)**j*comb(13,j)*comb(31-8*j,12) for j in range(3)))
    print("phase",n,"orbit outcomes",dict(classes),"of",len(atlas),"labelled masks",dict(counts),
          "of",sum(atlas.values()),"tables per mask",per,"certified tables",cert*per,
          "entire stratum",sum(atlas.values())*per,flush=True)
    return counts["counterexample"]
if not phase(9,start+175):
    phase(13,start+249)
print("learned margin exclusions",stats["learned"])
tmp.cleanup()
```
