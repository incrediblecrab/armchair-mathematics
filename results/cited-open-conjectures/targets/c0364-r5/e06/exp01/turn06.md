```python
from itertools import combinations, permutations
from functools import cache
from fractions import Fraction
from math import lcm
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, time
import numpy as np
from scipy.optimize import linprog

# Project the strict Horn test onto the 21 oriented boundary gaps. In
# trace-zero coordinates, 8 times the kth fundamental weight is integral.
@cache
def lr2(p,q,v):
    if any(x>y for x,y in zip(p,v)) or any(x>y for x,y in zip(q,v)): return 0
    cells=[(i,j) for i in range(len(v)) for j in range(v[i],p[i],-1)]
    used=[0]*len(q); val={}; hits=0
    def visit(k):
        nonlocal hits
        if k==len(cells):
            hits+=1
            return
        i,j=cells[k]
        for x in range(val.get((i-1,j),-1)+1,val.get((i,j+1),i)+1):
            if used[x]==q[x] or (x and used[x]==used[x-1]): continue
            used[x]+=1; val[i,j]=x
            visit(k+1)
            used[x]-=1; del val[i,j]
            if hits==2: return
    visit(0)
    return hits

H=[]
for r in range(1,8):
    by={}
    for I in combinations(range(8),r):
        p=tuple(i-j for j,i in reversed(tuple(enumerate(I))))
        by.setdefault(sum(p),[]).append((I,p))
    def coeff(I):
        return tuple(8*sum(i<k for i in I)-r*k for k in range(1,8))
    for a,L in by.items():
        for b,Q in by.items():
            for I,p in L:
                for J,q in Q:
                    for K,t in by.get(a+b,()):
                        if lr2(p,q,t)==1:
                            H.append(coeff(I)+coeff(J)+coeff([7-k for k in K]))
H=np.array(H,dtype=np.int64)
assert len(H)==8499
Hs=set(map(tuple,H.tolist()))
assert all(row[7:14]+row[:7]+row[14:]==row or row[7:14]+row[:7]+row[14:] in Hs for row in Hs)
assert all(row[7:]+row[:7] in Hs and row[:7][::-1]+row[7:14][::-1]+row[14:][::-1] in Hs for row in Hs)

N=1<<21; FULL=N-1
bits=1<<np.arange(21,dtype=np.int64)
def mask(x): return int((x>0)@bits)
def pack(t): return t[0]|(t[1]<<7)|(t[2]<<14)
def triple(w): return w&127,(w>>7)&127,w>>14
rev=[int(f'{i:07b}'[::-1],2) for i in range(128)]
@cache
def orbit(w):
    t=triple(w)
    return {pack(p) for z in (t,tuple(rev[i] for i in t)) for p in permutations(z)}
def close(s,up):
    a=np.zeros(N,dtype=np.bool_)
    if s: a[list(s)]=True
    for j in range(21):
        h=a.reshape(-1,2,1<<j)
        if up: h[:,1]|=h[:,0]
        else: h[:,0]|=h[:,1]
    return a
def mins(a):
    keep=a.copy()
    for j in range(21):
        h=a.reshape(-1,2,1<<j)
        keep.reshape(-1,2,1<<j)[:,1]&=~h[:,0]
    return np.flatnonzero(keep)
bad={FULL^mask(v) for v in H}
good=set()
proofs=Counter()
st=time.monotonic()
def classify(w):
    J=[i for i in range(21) if w>>i&1]
    T=np.ascontiguousarray(H[:,J])
    x=np.ones(len(J),dtype=np.int64)
    active=set()
    while True:
        slack=T@x
        if min(slack)>0:
            return True,sum(1<<j for j,z in zip(J,x) if z)
        kk=np.flatnonzero(slack<=0)
        kk=kk[np.argsort(slack[kk],kind='stable')[:40]]
        active.update(map(int,kk))
        ix=np.array(sorted(active))
        A=T[ix]
        sol=linprog(np.r_[np.zeros(len(J)),1.],A_ub=-np.column_stack([A,np.ones(len(A))]),
                    b_ub=-np.ones(len(A)),bounds=(0,None),method='highs-ds')
        assert sol.success
        if sol.fun>.5:
            f=[Fraction(float(z)).limit_denominator(10**7) for z in -sol.ineqlin.marginals]
            d=lcm(*(z.denominator for z in f))
            y=np.array([z.numerator*(d//z.denominator) for z in f],dtype=object)
            u=y@H[ix]
            assert min(y)>=0 and sum(y)>0 and all(u[j]<=0 for j in J)
            return False,FULL^mask(u)
        x=np.rint(sol.x[:-1]*10**6).astype(np.int64)
        assert np.all(x>=0) and np.min(A@x)>0

for step in range(100):
    impossible=close(bad,False)
    certified=close(good,True)
    assert not np.any(impossible & certified)
    unknown=~(impossible|certified)
    roots=mins(unknown)
    reps=[int(w) for w in roots if int(w)==min(orbit(int(w)))]
    print("round",step,"impossible",int(sum(impossible,dtype=np.int64)) if False else int(impossible.sum()),
          "strict-feasible",int(certified.sum()),"unknown",int(unknown.sum()),
          "minimal unknown",len(roots),"orbits",len(reps),flush=True)
    if not reps or time.monotonic()-st>170: break
    for w in reps:
        yes,certificate=classify(w)
        (good if yes else bad).update(orbit(certificate))
        proofs["integral strict witness" if yes else "integral nonpositive Horn combination"]+=1
        if time.monotonic()-st>170: break
impossible=close(bad,False); certified=close(good,True)
state=np.where(impossible,0,np.where(certified,2,1)).astype(np.uint8)
print("classification totals [impossible,unknown,strict]",np.bincount(state,minlength=3).tolist(),
      "LP/root certificates",dict(proofs),"elapsed",round(time.monotonic()-st,2),flush=True)

# For each pattern not proved impossible, compute the exact contraction
# bound independently of the flag statistic. Keep sides in their cyclic
# orientation; permuting arbitrary sides is valid for Horn feasibility,
# but is NOT used to preserve this particular hive coordinate system.
src=r'''
#include <array>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <vector>
using namespace std;
using P=array<int,2>;using T=array<int,3>;
struct UF{int p[45];UF(){for(int i=0;i<45;i++)p[i]=i;}
int root(int i){while(i!=p[i]){p[i]=p[p[i]];i=p[i];}return i;}
void join(int i,int j){i=root(i);j=root(j);p[j]=i;}};
P add(P p,P d,int k){return {p[0]+k*d[0],p[1]+k*d[1]};}
int main(int argc,char**argv){
 vector<unsigned char> st(1<<21);FILE*f=fopen(argv[1],"rb");
 if(!f || fread(st.data(),1,st.size(),f)!=st.size())abort();fclose(f);
 int id[9][9]{},nv=0,eq[128]{};
 for(int i=0;i<=8;i++)for(int j=0;i+j<=8;j++)id[i][j]=nv++;
 auto at=[&](P x){return id[x[0]][x[1]];};
 UF base;
 for(int i=0;i<=8;i++){base.join(0,id[i][0]);base.join(0,id[0][i]);base.join(0,id[i][8-i]);}
 P corner[3]={{0,0},{8,0},{0,8}},dir[3]={{1,0},{-1,1},{0,-1}},in[3]={{0,1},{-1,0},{1,-1}};
 vector<P> edges[3][128];
 for(int w=0;w<128;w++){int a=0;
 for(int b=1;b<=8;b++)if(b==8||(w>>(b-1)&1)){
 eq[w]+=(b-a)*(b-a-1)/2;
 for(int t=0;t<3;t++)for(int h=1;h<b-a;h++)for(int u=a;u<b-h;u++){
 P x=add(add(corner[t],dir[t],u),in[t],h);
 edges[t][w].push_back({at(x),at(add(x,dir[t],1))});}a=b;}}
 map<T,int> hist;map<P,int> mismatch;map<P,T> example;
 for(int a=0;a<128;a++){UF A=base;for(P e:edges[0][a])A.join(e[0],e[1]);
 for(int b=0;b<128;b++){UF B=A;for(P e:edges[1][b])B.join(e[0],e[1]);
 for(int c=0;c<128;c++){int k=st[a+(b<<7)+(c<<14)];if(!k)continue;
 UF C=B;for(P e:edges[2][c])C.join(e[0],e[1]);int ub=-1;
 for(int i=0;i<45;i++)ub+=(C.p[i]==i);
 int stat=21-eq[a]-eq[b]-eq[c];hist[{k,stat,ub}]++;
 if(ub!=stat){mismatch[{k,stat}]++;example.emplace(P{k,stat},T{a,b,c});}
 }}}
 for(int k=1;k<=2;k++){
 printf("state=%d (stat,contraction bound):count for stat<=3\n",k);
 for(auto kv:hist)if(kv.first[0]==k && kv.first[1]<=3)
 printf(" (%d,%d):%d",kv.first[1],kv.first[2],kv.second);
 puts("");printf("mismatches at all statistics (stat:count:first gap masks):\n");
 for(auto kv:mismatch)if(kv.first[0]==k){auto w=example.at(kv.first);
 printf(" %d:%d:(%d,%d,%d)",kv.first[1],kv.second,w[0],w[1],w[2]);}puts("");}
}
'''
with TemporaryDirectory() as td:
    p=Path(td)/"class.cc";p.write_text(src);exe=str(Path(td)/"class")
    f=Path(td)/"state"; state.tofile(f)
    subprocess.run(["c++","-O3","-std=c++17",str(p),"-o",exe],check=True)
    subprocess.run([exe,str(f)],check=True)
```
