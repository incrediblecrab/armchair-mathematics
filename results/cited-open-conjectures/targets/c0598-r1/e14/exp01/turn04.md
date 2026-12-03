```python
from itertools import combinations, permutations, product
from collections import Counter
import ctypes, shutil, subprocess, tempfile, time
from pathlib import Path
import numpy as np

start=time.monotonic()
closed3=set(map(int,"5 7 23 27 37 38 39 54 55 59 71 87 90 91 100 103 107 116 118 123 133 135 165 166 167 182 183 228 231 244 246 263 265 267 310 311 319 344 346 347 358 359 361 363 374 379 391 393 438 439 447 456 457 486 487 489 502 513 514 515 530 531 538 563 576 579 592 594 595 602 611 619 627 771 786 787 792 794 795 803 809 811 815 834 835 850 851 867 875 883 943".split()))
work=Path(tempfile.mkdtemp(prefix="p8-ledger-rebuild-"))
# Store forbidden target masks as 64-bit words; restrict both endpoints to
# feasible masks only after intersecting the two separate forbidden relations.
src=r'''
#include <cstdint>
#include <vector>
#include <algorithm>
using namespace std;
extern "C" void compat(int n,int nr,const int* a,uint64_t* out){
 int N=1<<n,W=N/64;vector<uint64_t> ban0(N*W),ban1(N*W);
 vector<vector<int>> idx(N);vector<vector<pair<int,uint64_t>>> sparse(N);
 int last=-1;vector<int> touched;
 for(int k=0;k<nr;k++){
  int U=a[4*k],x=a[4*k+1],y=a[4*k+2],z=a[4*k+3];
  if(U!=last){for(int h:touched){idx[h].clear();sparse[h].clear();}touched.clear();last=U;}
  for(int h:{x,y})if(idx[h].empty()){
   touched.push_back(h);int f=(N-1)^U;for(int s=f;;s=(s-1)&f){
    int i=h|s;idx[h].push_back(i);int w=i>>6;uint64_t b=uint64_t(1)<<(i&63);
    if(sparse[h].empty()||sparse[h].back().first!=w)sparse[h].emplace_back(w,b);
    else sparse[h].back().second|=b;
    if(!s)break;}}
  auto &M=z?ban1:ban0;for(int i:idx[x]){auto p=M.data()+i*W;for(auto [w,b]:sparse[y])p[w]|=b;}
 }
 for(int i=0;i<N*W;i++)out[i]=~(ban0[i]&ban1[i]);
 for(int i=0;i<N;i++)out[i*W+(i>>6)]|=uint64_t(1)<<(i&63);
}
'''
(work/"s.cpp").write_text(src)
subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17","-fPIC","-shared",str(work/"s.cpp"),"-o",str(work/"s.so")],check=True)
compat=ctypes.CDLL(str(work/"s.so")).compat
compat.argtypes=[ctypes.c_int,ctypes.c_int,np.ctypeslib.ndpointer(np.int32,flags="C_CONTIGUOUS"),np.ctypeslib.ndpointer(np.uint64,flags="C_CONTIGUOUS")];compat.restype=None

def bits(s):
    while s:
        b=s&-s;yield b.bit_length()-1;s^=b

def mask(seq):
    s=0
    for v in seq:s|=1<<v
    return s

pairs=list(combinations(range(5),2))
def seed(m):
    A=[0]*12
    for i,j in ([(i,i+1) for i in range(6)]+[(i,i+7) for i in range(5)]
                +[(6,i+7) for i in range(5)]+[(7+x,7+y) for b,(x,y) in enumerate(pairs) if m>>b&1]):
        A[i]|=1<<j;A[j]|=1<<i
    return A

def orbit(m,A):
    w=[6,11,10,9,8,7]
    if not all(A[7]>>i&1 for i in w[:-1]):return (m,)
    h=sum(1<<j for j,(x,y) in enumerate(pairs) if A[w[x]]>>w[y]&1)
    return tuple(sorted({m,h}))

def pieces(A,U):
    end=0
    for i in bits(U):
        d=(A[i]&U).bit_count()
        if d>2:return ()
        if d<2:end|=1<<i
    f=[]
    while U:
        if not (end&U):return ()
        x=next(bits(end&U));p=[]
        while True:
            p.append(x);U^=1<<x;q=A[x]&U
            if not q:break
            x=next(bits(q))
        f.append(tuple(p))
    return f

def ori(p):return (p,) if len(p)==1 else (p,p[::-1])
def extend(A,t):return [a|(((t>>i)&1)<<len(A)) for i,a in enumerate(A)]+[t]
def check(A,p):
    return len(p)==len(set(p))==8 and all(bool(A[p[i]]>>p[j]&1)==(j==i+1) for i in range(8) for j in range(i+1,8))

def one(A):
    n=len(A);full=(1<<n)-1;bad=bytearray(full+1)
    for s in combinations(range(n),7):
        U=mask(s);f=pieces(A,U)
        if len(f)==1:xs=[1<<p[0] for p in ori(f[0])]
        elif len(f)==2:xs=[(1<<p[0])|(1<<q[0]) for p in ori(f[0]) for q in ori(f[1])]
        else:continue
        free=full^U
        for x in xs:
            h=free
            while True:
                bad[x|h]=1
                if not h:break
                h=(h-1)&free
    return sum(1<<i for i,b in enumerate(bad) if not b)

def tworules(A,verify):
    n=len(A)
    for s in combinations(range(n),6):
        U=mask(s);f=pieces(A,U);l=len(f)
        if not 1<=l<=3:continue
        seen=set()
        for pp in permutations(f):
            for oriented in product(*map(ori,pp)):
                for g in range(l+1):
                    for h in range(g,l+1):
                        if any(j!=g and j!=h for j in range(1,l)):continue
                        p=[]
                        for i in range(l+1):
                            if i==g:p.append(n)
                            if i==h:p.append(n+1)
                            if i<l:p.extend(oriented[i])
                        k=p.index(n);j=p.index(n+1)
                        x=mask(p[v] for v in (k-1,k+1) if 0<=v<8 and p[v]<n)
                        y=mask(p[v] for v in (j-1,j+1) if 0<=v<8 and p[v]<n)
                        z=int(j==k+1);rule=(U,x,y,z)
                        if rule not in seen:
                            if verify:assert check(extend(extend(A,x),y|(z<<n)),p)
                            seen.add(rule);yield rule

N=12;full=(1<<(1<<N))-1
hits=[sum(1<<t for t in range(1<<N) if t>>i&1) for i in range(N)]
free=[full]*(1<<N)
for d in range(1,len(free)):
    b=d&-d;free[d]=free[d^b]&~hits[b.bit_length()-1]
required=[(tuple(range(5)),6)]+[(tuple(j for j in range(6) if j!=i),7+i) for i in range(5)]
def domains(A,F):
    guard=[0]*(1<<N);nb=[a|1<<i for i,a in enumerate(A)]
    for d in range(1,len(guard)):
        b=d&-d;guard[d]=guard[d^b]|nb[b.bit_length()-1]
    obs=set();minimum=1<<20;ties=set()
    for c,r in required:
        for mv in product(*(tuple(bits(nb[i])) for i in c)):
            d=mask(mv)
            if nb[r]&~guard[d]:continue
            u=hits[r]&F&free[d];obs.add(u);q=u.bit_count()
            if q<minimum:minimum=q;ties.clear()
            if q==minimum:ties.add((u,tuple(sorted(mv))))
    return obs,ties

def prune(A,F,obs,m):
    ds=[]
    for u in sorted(obs,key=int.bit_count):
        if not any((d&u)==d for d in ds):ds.append(u)
    arr=np.array(list(tworules(A,m in (23,267,571))),dtype=np.int32,order="C")
    out=np.empty((4096,64),dtype=np.uint64)
    compat(12,len(arr),arr,out)
    rows=[int.from_bytes(w.tobytes(),"little") for w in out]
    R=F;rounds=[]
    while True:
        S=R
        for d in ds:
            supp=0
            for i in bits(d&R):
                supp|=rows[i]
                if not S&~supp:break
            S&=supp
            if not S or not d&S:break
        if not S or any(not d&S for d in ds):return False,len(ds),rounds
        if S==R:return True,len(ds),rounds
        rounds.append((R^S).bit_count());R=S

positive=[];pairs_closed=[];tieinfo={};ls={}
for m in range(1024):
    A=seed(m);o=orbit(m,A)
    if m!=min(o):continue
    if any(len(pieces(A,mask(s)))==1 for s in combinations(range(12),8)):continue
    F=one(A);obs,ties=domains(A,F)
    if 0 in obs:continue
    positive.extend(o)
    ok,nd,rounds=prune(A,F,obs,m)
    if not ok:pairs_closed.extend(o)
    if m in (23,267,571):print("root pair AC",m,ok,"minimal domains",nd,"strict complete sweeps",rounds,flush=True)
    if ok and m not in closed3:
        tt=set(t for u,D in ties for t in bits(u))
        us=set(u for u,D in ties)
        tieinfo[m]=(len(ties),len(us),len(tt))
        ls[m]=list(o)
print("Rebuilt positive",len(positive),"pair closures",len(pairs_closed),sorted(pairs_closed))
live=sorted(set(positive)-closed3-set(pairs_closed)-{571})
reps=[m for m in tieinfo if m!=571]
print("Independent union: first game + root pair AC + reported 571: labelled/reps remaining",len(live),len(reps))
print("Extra pair closures outside turn 3",sorted(set(pairs_closed)-closed3))
print("Doubleton orbits remaining",[ls[m] for m in reps if len(ls[m])>1])
print("Minimizer diversity: total distinct (domain,D); distinct domains; distinct types (sums over live reps)",
      [sum(tieinfo[m][j] for m in reps) for j in range(3)])
print("Live reps with alternative minimum domains:",[(m,tieinfo[m]) for m in reps if tieinfo[m][1]>1])
print("LIVE",live,"seconds",round(time.monotonic()-start,1),flush=True)
```

