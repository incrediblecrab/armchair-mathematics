```python
from collections import Counter
from itertools import combinations
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Joint search over all mixed splits: a tripled high type may have 0,1,2,3
# copies in A, and the five singletons 0,1,2,3,4 may be assigned arbitrarily.
start = monotonic()
R = 17
H = tuple((4+t) << (j-2) for j in range(2,R) for t in range(4)
          if (4+t) << (j-2) > 4)
V = tuple(range(5))+H
pool = IDPool()
new = pool.id
sat = Solver(name="cadical195")
cl = sat.add_clause
a,b,pres = {},{},{}
for v in V:
    if v<5:
        a[v,1]=new()
        b[v,1]=-a[v,1]
    else:
        p=pres[v]=new()
        for i in (1,2,3):
            a[v,i],b[v,i]=new(),new()
        cl([-a[v,1],p])
        for i in (1,2): cl([-a[v,i+1],a[v,i]])
        for i in (1,2,3):
            z,w=b[v,i],a[v,4-i]
            cl([-z,p]);cl([-z,-w]);cl([z,-p,w])
for lits,k in ((list(pres.values()),38),(list(a.values()),64)):
    sat.append_formula(CardEnc.equals(lits,bound=k,vpool=pool,
                                      encoding=EncType.seqcounter).clauses)

def xor(x,y):
    z=new()
    for i in (0,1):
        for j in (0,1):
            cl([(-x if i else x),(-y if j else y),z if i^j else -z])
    return z
def both(x,y):
    z=new()
    cl([-x,-y,z]);cl([-z,x]);cl([-z,y])
    return z
false=new()
cl([-false])
units={v:(xor(xor(a[v,1],a[v,2]),a[v,3]) if v>=5 else a[v,1]) for v in V}
for j in range(R):
    l=h=false
    for v in V:
        if not (v>>j)&1: continue
        t=units[v]
        h=xor(h,both(l,t))
        if v>=5: h=xor(h,a[v,2])
        l=xor(l,t)
    cl([-l]);cl([-h])

# Generate signed equal-sum profiles from residue-kernel vectors. Changing
# a coefficient c in {1,2,3} to c-4 moves copies to the opposite side.
# These templates only accelerate SAT; a missed template cannot certify
# the absence of an exchange.
src=r'''
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
int W,D,K,u[8],c[8];
vector<int> vs;
int add(int a,int b){int m=(1<<W)-1;return a^b^(((a&b)&m)<<W);}
void emit(char side,int d,int n,int delta,int neg){
    cout<<side<<" "<<n<<" "<<delta;
    for(int i=0;i<d;i++){
        int m=(neg>>i)&1?c[i]-4:c[i];
        cout<<" "<<(m<0?-1:1)*(4*u[i]+abs(m));
    }
    cout<<"\n";
}
void co(int i,int d,int s,int l){
    if(i<d){
        for(int m=1;m<=3;m++){
            s=add(s,u[i]);c[i]=m;co(i+1,d,s,l+m);
        }
        return;
    }
    if(s)return;
    if(l<=K+4)emit('Z',d,l,0,0);
    for(int neg=1;neg<(1<<d)-1;neg++){
        int delta=4-l+4*__builtin_popcount(unsigned(neg));
        if(abs(delta)>1)continue;
        int x=delta<0;
        for(int i=0;i<d;i++)if((neg>>i)&1)x+=4-c[i];
        if(x<=K)emit('E',d,x,delta,neg);
    }
}
void pick(int i,int d,int first,int all){
    if(i==d){
        if(!(all&1))return;
        int once=0,twice=0;
        for(int j=0;j<d;j++){twice|=once&u[j];once|=u[j];}
        if(once!=twice)return;
        co(0,d,0,0);return;
    }
    for(int j=first;j<=(int)vs.size()-(d-i);j++){
        u[i]=vs[j];pick(i+1,d,j+1,all|u[i]);
    }
}
int main(int argc,char**argv){
    W=atoi(argv[1]);D=atoi(argv[2]);K=atoi(argv[3]);
    for(int j=0;j<W;j++)for(int t=1<<min(2,j);t<2<<min(2,j);t++)
        vs.push_back(t<<max(0,j-2));
    for(int d=2;d<=D;d++)pick(0,d,0,0);
}
'''
KMAX=8
Z={}
ZN={}
for side,cap in (('A',a),('B',b)):
    for n in range(KMAX+5):
        Z[side,n]=new()
        ZN[side,n]=new()
    cl([ZN[side,0]])
    for n in range(KMAX+5):
        cl([-ZN[side,n],Z[side,n]])
        if n<KMAX+4:
            cl([-ZN[side,n],-cap[0,1],Z[side,n+1]])

pending=[set() for _ in range(KMAX+1)]
zclauses=set()
def load(raw):
    for line in raw.splitlines():
        s,n,delta,*xs=line.split()
        n,delta=int(n),int(delta)
        ts=[(abs(i)//4, abs(i)%4, i<0) for i in map(int,xs)]
        w=max(v for v,_,_ in ts).bit_length()
        for shift in range(R-w+1):
            terms=[(v<<shift,m,left) for v,m,left in ts]
            if any((v,m) not in a for v,m,_ in terms):continue
            if s=="Z":
                for side,cap in (('A',a),('B',b)):
                    if side=='A' and n>KMAX:continue
                    zclauses.add(tuple(sorted([-cap[v,m] for v,m,_ in terms]+[ZN[side,n]])))
            else:
                c=[-(a if left else b)[v,m] for v,m,left in terms]
                if delta:c.append(-(b if delta>0 else a)[0,1])
                pending[n].add(tuple(sorted(c)))

def perms(sign):
    return [[sum(((((s>>(2*i))&3)+sign*((t>>(2-i))&1))%4)<<(2*i)
                 for i in range(3)) for s in range(64)] for t in range(8)]
minus,plus=perms(-1),perms(1)
rng=Random(170010)
def certify(m):
    A=Counter(v for (v,i),z in a.items() if z in m)
    B=Counter(v for (v,i),z in b.items() if z in m)
    assert sum(A.values())==64 and sum(B.values())==55
    assert all(A[v]+B[v] in ((1,) if v<5 else (0,3)) for v in V)
    assert all(sum(n*((v>>i)&1) for v,n in A.items())%4==0 for i in range(R))
    d=[1]+[0]*63;e=d[:];trace=[]
    for j in reversed(range(R)):
        rows=[]
        for inside,terms in ((True,A),(False,B)):
            for v,n in terms.items():
                if max(v.bit_length()-1,0)!=j:continue
                t=(v<<2)>>j
                p,sh=(plus[t],64) if inside else (minus[t],1)
                for _ in range(n):
                    rows.append((v,inside,p,sh,d))
                    d=[z|(d[k]<<sh) for z,k in zip(d,p)]
                    e=[z+(e[k]<<120) for z,k in zip(e,minus[t])]
        trace.append(rows)
        d=d[::4]+[0]*48;e=e[::4]+[0]*48
    layers=[x for x in range(52) if (d[0]>>(65*x+4))&1]
    count=(e[0]>>(120*68))&((1<<120)-1)
    assert bool(layers)==bool(count)
    return A,B,layers,count,trace
def paths(trace,x):
    seen=set()
    for i in range(12):
        pos,s=65*x+4,0
        L=[];U=[]
        for rows in reversed(trace):
            s*=4
            for v,inside,p,sh,d in reversed(rows):
                skip=(d[s]>>pos)&1
                take=pos>=sh and (d[p[s]]>>(pos-sh))&1
                if take and (not skip or i==1 or (i>1 and rng.getrandbits(1))):
                    (L if inside else U).append(v)
                    pos,s=pos-sh,p[s]
                else: assert skip
        assert (pos,s,len(L),len(U))==(0,0,x,x+4)
        assert all((sum((v>>j)&1 for v in L)-sum((v>>j)&1 for v in U))%4==0
                   for j in range(R))
        seen.add((tuple(sorted(L)),tuple(sorted(U))))
    return seen

active=set()
def activate(c):
    if c not in active:
        active.add(c);cl(list(c))
def lift(L,U):
    support=0
    for v in L+U:support|=v
    lo=(support&-support).bit_length()-1
    w=support.bit_length()-lo
    for rev in (0,1):
        f={v:v>>lo for v in L+U}
        if rev:f={v:int(f"{z:0{w}b}"[::-1],2) for v,z in f.items()}
        for sh in range(R-w+1):
            l=Counter(f[v]<<sh for v in L);u=Counter(f[v]<<sh for v in U)
            if any(k not in a for k in l.items()) or any(k not in b for k in u.items()):
                continue
            activate(tuple(sorted([-a[k] for k in l.items()]+[-b[k] for k in u.items()])))

with TemporaryDirectory() as tmp:
    f=Path(tmp)/"kern.cc";exe=Path(tmp)/"kern"
    f.write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(f),"-o",str(exe)],check=True)
    raw=subprocess.check_output([str(exe),"6","5",str(KMAX)],text=True)
    load(raw)
print("zero-profile implications",len(zclauses),"localized signed clauses by x",
      [len(c) for c in pending],flush=True)
for c in zclauses:cl(list(c))

# Provide valid split phases rather than asking SAT to discover the first
# 64-term anchor from scratch. Phases do not exclude any models.
seedA=(5,6,7,8,12,16,20,24,40,48,64,96,160,192,256,320,512,640,768,896)
seedB=tuple(v for v in H if v%1024==0)[:18]
ph=[]
for v in H:
    ph.append(pres[v] if v in seedA+seedB else -pres[v])
for (v,i),z in a.items():
    ph.append(z if v in seedA or 1<=v<=4 else -z)
sat.set_phases(ph)
hist=Counter()
best=-1
done=False
for K in range(KMAX+1):
    for c in pending[K]:activate(c)
    cl([-Z['A',K],-Z['B',K+4]])
    while monotonic()-start<246:
        sat.conf_budget(12000)
        ans=sat.solve_limited()
        if ans is None:continue
        if not ans:
            print("UNSAT: all mixed splits with the five specified singletons have x <=",
                  K,flush=True)
            done=True;break
        A,B,ls,n,tr=certify(set(sat.get_model()))
        x=ls[0] if ls else 52
        hist[x]+=1
        if x>best:
            best=x
            print("new maximum minimum x",x,"unrestricted indexed N68",n,
                  "exchange layers",ls,"A capacities",sorted(A.items()),
                  "B capacities",sorted(B.items()),flush=True)
        if not ls:
            done=True;break
        if x>K:
            print("cutoff",K,"survives; exact minimum",x,flush=True)
            break
        before=len(active)
        for t in ls:
            if t>K:break
            for L,U in paths(tr,t):lift(L,U)
        assert len(active)>before
    if done or monotonic()-start>=246:break
print("unrestricted model checks",sorted(hist.items()),"active exchange clauses",len(active),
      "last cutoff",K,"conclusive at last cutoff",done,flush=True)
sat.delete()
```
