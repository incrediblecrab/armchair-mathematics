```python
import itertools, math, time, tempfile, pathlib, subprocess, hashlib
from collections import Counter
import numpy as np
from pysat.solvers import Solver

# Batch the blocking disjunctions before searching for a surviving matrix.
# A cut literal is E(X)>=k, where M=15*S-4*E-D, sum(E)=16, sum(D)=5.
# Add direct incompatibilities between cut literals: if both cuts fail,
# k+l <= 16+E(X intersection Y). This avoids rediscovering the same
# two-cut contradictions separately for different margin pairs.
start=time.monotonic()
cpp=r'''
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
int pc(int m){return __builtin_popcount((unsigned)m);}
int upper(int h){return min({16,3*h,2*h+2});}
struct Side {int role; array<int,5> v; array<int,32> t{};};
struct Pair {double score;int r,c;vector<int> lits;};
int main(int argc,char**argv){
 int code=atoi(argv[1]),mask[1024]{},n=0;
 for(int i=0;i<5;i++)for(int j=0;j<5;j++)if(code>>(5*i+j)&1){
   for(int a=0;a<32;a++)if(a>>i&1)for(int b=0;b<32;b++)if(b>>j&1)mask[32*a+b]|=1<<n;
   n++;
 }
 if(n!=17)return 2;
 vector<Side> u[2];
 for(int side=0;side<2;side++)for(int role=-1;role<5;role++){
   array<int,5> res{};
   if(role>=0)for(int i=0;i<5;i++)res[i]=i==role?0:8;
   int units=role<0?6:4;
   for(int a=0;a<=units;a++)for(int b=0;b<=units-a;b++)
   for(int c=0;c<=units-a-b;c++)for(int d=0;d<=units-a-b-c;d++){
     Side s{role,{a,b,c,d,units-a-b-c-d}};bool ok=true;
     for(int i=0;i<5;i++){
       s.v[i]=16*s.v[i]+res[i];
       int m=side?mask[32*31+(1<<i)]:mask[32*(1<<i)+31],h=pc(m);
       // Optimistic over E, pessimistic over D (this is the robust bank).
       if(s.v[i]>15*h-min(5,3*h)-4*(16-upper(17-h)))ok=false;
     }
     if(!ok)continue;
     for(int m=0;m<32;m++)for(int i=0;i<5;i++)if(m>>i&1)s.t[m]+=s.v[i];
     u[side].push_back(s);
   }
 }
 vector<Pair> by[6][6];
 for(int r=0;r<(int)u[0].size();r++)for(int c=0;c<(int)u[1].size();c++){
   auto &R=u[0][r],&C=u[1][c]; vector<int> lits;bool bad=false;
   for(int i=1;i<32&&!bad;i++){
     if(!R.t[i])continue;
     bool rz=false;for(int a=0;a<5;a++)if((i>>a&1)&&!R.v[a])rz=true;
     if(rz)continue;
     for(int j=1;j<32;j++){
       if(R.t[i]+C.t[j]<=96)continue;
       bool cz=false;for(int a=0;a<5;a++)if((j>>a&1)&&!C.v[a])cz=true;
       if(cz)continue;
       int m=mask[32*i+j],h=pc(m);
       int g=15*h-min(5,3*h)+97-R.t[i]-C.t[j];
       if(g<=4*(16-upper(17-h))){bad=true;break;}
       int k=(g+3)/4;if(k>upper(h))continue;
       lits.push_back((k<<17)|m);
     }
   }
   if(bad)continue;
   sort(lits.begin(),lits.end(),[](int a,int b){
     return (a>>17)!=(b>>17)?a<b:pc(a&131071)!=pc(b&131071)?pc(a&131071)>pc(b&131071):a<b;
   });
   vector<int> keep;double score=0;
   for(int z:lits){
     int k=z>>17,m=z&131071;bool redundant=false;
     for(int t:keep)if(k-(t>>17)>=upper(pc(m&~(t&131071)))){redundant=true;break;}
     if(redundant)continue;
     keep.push_back(z);
     // Ordering heuristic only. No floating point quantity is a constraint.
     double h=pc(m),sd=sqrt(.2+h*(17-h)/16.);
     score+=erfc((k-.5-16*h/17)/(1.4142135623730951*sd));
   }
   by[R.role+1][C.role+1].push_back({score,r,c,move(keep)});
 }
 for(auto &row:by)for(auto &g:row){
   sort(g.begin(),g.end(),[](const Pair&a,const Pair&b){
     if(a.score!=b.score)return a.score<b.score;
     return make_pair(a.r,a.c)<make_pair(b.r,b.c);
   });
   if(g.empty())continue;
   int ar=u[0][g[0].r].role,ac=u[1][g[0].c].role;
   int lim=ar<0&&ac<0?2400:ar<0||ac<0?350:75;
   for(int i=0;i<min(lim,(int)g.size());i++){
     auto &p=g[i];auto &r=u[0][p.r],&c=u[1][p.c];
     cout<<ar<<" "<<ac;
     for(int x:r.v)cout<<" "<<x;for(int x:c.v)cout<<" "<<x;
     for(int x:p.lits)cout<<" "<<x;cout<<"\n";
   }
 }
}
'''
class Master:
    def var(self): self.n+=1;return self.n
    def add(self,*a):
        if 1 not in a:self.s.add_clause([x for x in a if x!=-1])
    def ge(self,m,k):
        if k<=0:return 1
        if k>3*m.bit_count():return -1
        if not m&(m-1):return self.v[m.bit_length()-1][k-1]
        z=self.g.get((m,k))
        if z:return z
        z=self.var();self.g[m,k]=z
        f=(m&-m).bit_length()-1;l=m.bit_length()-1;b=(f^l).bit_length()
        cut=((l>>b)<<b)+(1<<(b-1));a=m&((1<<cut)-1);b=m^a
        na=3*a.bit_count();nb=3*b.bit_count()
        for i in range(max(0,k-nb),min(k,na)+1):self.add(z,-self.ge(a,i),-self.ge(b,k-i))
        for i in range(max(0,k-1-nb),min(k-1,na)+1):self.add(-z,self.ge(a,i+1),self.ge(b,k-i))
        return z
    def __init__(self,code):
        self.s=Solver(name="cadical195");self.s.add_clause([1]);self.n=1;self.g={}
        self.v=[[self.var() for i in range(3)] for j in range(17)]
        for a,b,c in self.v:self.add(-c,b);self.add(-b,a)
        for a,b,c in itertools.combinations(self.v,3):self.add(-a[2],-b[2],-c[2])
        self.full=(1<<17)-1
        self.add(self.ge(self.full,16));self.add(-self.ge(self.full,17))
        self.roles=[[self.var() for i in range(5)] for j in range(2)]
        for side in self.roles:
            self.add(*side)
            for x,y in itertools.combinations(side,2):self.add(-x,-y)
        self.literal={};self.packs=[]
        self.edges=[(i,j) for i in range(5) for j in range(5) if code>>(5*i+j)&1]
    def lit(self,z):
        q=self.literal.get(z)
        if q:return q
        m=z&131071;k=z>>17
        q=self.ge(m,k) if m.bit_count()<=8 else -self.ge(m^self.full,17-k)
        self.literal[z]=q;return q
    def insert(self,data):
        for line in data.splitlines():
            ar,ac,*vals=map(int,line.split());R=vals[:5];C=vals[5:10]
            assert sum(R)==sum(C)==96
            for role,marg in ((ar,R),(ac,C)):
                assert all(x%16==(0 if role<0 or i==role else 8) for i,x in enumerate(marg))
            self.packs.append((ar,ac,R,C,vals[10:]))
            guard=[-self.roles[h][t] for h,t in enumerate((ar,ac)) if t>=0]
            self.add(*guard,*(self.lit(z) for z in vals[10:]))
    def strengthen(self):
        zz=np.array(list(self.literal),dtype=np.int32)
        if not len(zz):return 0
        masks=zz&131071;ks=zz>>17
        ub=np.array([min(16,3*i.bit_count(),2*i.bit_count()+2) for i in range(131072)],dtype=np.int8)
        lits=[self.literal[int(z)] for z in zz];num=0
        for i in range(len(zz)):
            for j in np.flatnonzero(ks[:i]+ks[i]>16+ub[masks[:i]&masks[i]]):
                self.add(-lits[i],-lits[j]);num+=1
        return num
    def model(self):
        pos={x for x in self.s.get_model() if x>0}
        E=np.array([sum(q in pos for q in v) for v in self.v])
        assert E.sum()==16 and (E==3).sum()<=2
        roles=[next(i for i,v in enumerate(side) if v in pos) for side in self.roles]
        return E,roles

H=np.array([[(m>>i)&1 for i in range(5)] for m in range(32)],dtype=np.int16)
def compositions(n,k):
    if k==1:yield (n,);return
    for i in range(n+1):
        for v in compositions(n-i,k-1):yield (i,)+v
def all_margins(y):
    # x is arbitrary here, but distinct from y. Its choice matters only
    # to this diagnostic for a surviving model, not to the UNSAT certificates.
    x=next(i for i in range(5) if i!=y)
    v=np.ones(5,dtype=int);v[x]=-1;v[y]=-2
    U=[]
    for t in range(16):
        r=t*v%16
        U.extend(16*np.array(z)+r for z in compositions((96-int(r.sum()))//16,5))
    U=np.array(U,dtype=np.int16)
    return U,U@H.T,x
def diagnostics(m,E,ys):
    S=np.zeros((5,5),dtype=np.int16);B=S.copy()
    for (i,j),e in zip(m.edges,E):S[i,j]=1;B[i,j]=15-4*e
    Z=H@S@H.T
    L=H@B@H.T-np.minimum(5,3*Z)
    # Independently check every applicable pair's FULL 1024-cut system.
    applicable=0
    for ar,ac,R,C,_ in m.packs:
        if (ar>=0 and ar!=ys[0]) or (ac>=0 and ac!=ys[1]):continue
        applicable+=1
        assert np.any((H@R)[:,None]+(H@C)[None,:]>96+L)
    def witness(cap):
        U,T,x=all_margins(ys[0]);V,W,y=all_margins(ys[1])
        rr=np.flatnonzero(np.all(U<=cap[[1,2,4,8,16],31],axis=1))
        cc=np.flatnonzero(np.all(V<=cap[31,[1,2,4,8,16]],axis=1))
        for r in rr:
            b=(96+cap-T[r,:,None]).min(0)
            hits=cc[np.all(W[cc]<=b,axis=1)]
            if len(hits):
                return (U[r].tolist(),V[hits[0]].tolist()),(x,y)
        return None,(x,y)
    pair,xs=witness(L)
    if pair is not None:return applicable,"all-D robust witness",pair
    # No robust pair is not an actual counterexample. Construct and check
    # one real remainder placement before interpreting this survivor.
    M=B.copy();left=5
    for (i,j),e in zip(m.edges,E):
        d=min(left,2 if e==3 else 3);M[i,j]-=d;left-=d
    assert left==0 and M.sum()==186 and (M>0).sum()==17 and (M//4).sum()==35
    pair,xs=witness(H@M@H.T)
    if pair is not None:return applicable,"actual witness",pair
    oi=[[x]+[z for z in range(5) if z not in (x,y)]+[y] for x,y in zip(xs,ys)]
    M=M[np.ix_(*oi)];U,T,x=all_margins(4);assert x==0
    cuts=np.minimum(U[:,None,:],(H@M)[None,:,:]).sum(2)
    d=hashlib.sha256()
    for r in T:
        bad=r[None,:]>cuts
        assert bad.any(1).all()
        d.update(bad.argmax(1).astype(np.uint8).tobytes())
    return applicable,"CERTIFIED N96=0",(M.tolist(),d.hexdigest())

with tempfile.TemporaryDirectory() as td:
    p=pathlib.Path(td)
    (p/"bank.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17",str(p/"bank.cpp"),"-o",str(p/"bank")],check=True)
    proved=[]
    for code,weight in [(24755627,28800),(26983783,28800),(26983883,28800),
                        (29080871,28800),(29080997,28800),(33008869,28800),
                        (33144037,28800),(33144229,28800),(20430247,14400),
                        (22658539,14400),(24622439,14400)]:
        if time.monotonic()-start>236:break
        now=time.monotonic();m=Master(code)
        data=subprocess.check_output([str(p/"bank"),str(code)],text=True)
        m.insert(data);extra=m.strengthen()
        digest=hashlib.sha256(data.encode()).hexdigest()[:16]
        ready=time.monotonic()
        result=None
        while time.monotonic()-ready<24 and time.monotonic()-start<258:
            m.s.conf_budget(2500);result=m.s.solve_limited()
            if result is not None:break
        print("orbit",code,"weight",weight,"static pairs",len(m.packs),"distinct cut tests",len(m.literal),
              "two-cut exclusions",extra,"bank digest prefix",digest,"prep sec",round(ready-now,2),
              "solver",result,"conflicts",m.s.accum_stats()["conflicts"],"elapsed",round(time.monotonic()-start,1),flush=True)
        if result is False:proved.append((code,weight))
        if result is True:
            E,ys=m.model()
            d=diagnostics(m,E,ys)
            print("bank survivor (not by itself a counterexample):",E.tolist(),ys,d,flush=True)
            if d[1]=="CERTIFIED N96=0":break
        m.s.delete()
    print("new complete orbit certificates",proved,"cumulative labeled supports",
          32625+sum(v for _,v in proved),"/ 1081575")
```
