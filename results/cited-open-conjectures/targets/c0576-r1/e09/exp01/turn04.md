```python
from itertools import combinations, permutations, product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import numpy as np

# Entire a=13, m=11 shard. Only the internal line heights x and the
# exterior lines B of height 2 are projected; height-1 lines remain free.
def mask(s): return sum(1 << (int(i)-1) for i in s)
def sub(s,t): return s&t == s
p=[1<<i for i in range(8)]
L=[s|t for s,t in combinations(p,2)]
pairs=list(map(mask,("15","26","37","48")))
quads={s|t for s,t in combinations(pairs,2)}-{mask("1357")}
H=sorted(quads|{i|j|k for i,j,k in combinations(p,3) if not any(sub(i|j|k,F) for F in quads)})
flats=[0]+p+L+H+[255]
def image(s,f): return sum(1<<f[i] for i in range(8) if s>>i&1)
aut=[{s:image(s,f) for s in L+H} for f in permutations(range(8))
     if {image(s,f) for s in quads}==quads]
ids={s:i for i,s in enumerate(L+H)}

def instances(T):
    I=[i for i in L if sub(i,T)]
    xs=[]
    def gen(x):
        j=len(x)
        if j==len(I): xs.append(x); return
        ub=min([11-sum(y for i,y in zip(I,x) if i&q) for q in p if I[j]&q]
               +[11-y for i,y in zip(I,x) if not i&I[j]])
        for v in range(ub+1): gen(x+(v,))
    gen(())
    X=np.array(xs,dtype=np.int32)
    base=55-(X*(X-1)//2+X*(X<=9)).sum(axis=1)
    out=[q for q in p if not T&q]
    pure={()}
    for q in out:
        star=sorted(q|s for s in out if q!=s)
        for k in range(1,len(star)+1): pure.update(combinations(star,k))
    stab=[f for f in aut if f[T]==T]
    seen=set()
    for x in product(*([[0]+[s|q for q in out] for s in p if T&s])):
        for y in pure:
            B=tuple(sorted(y+tuple(i for i in x if i)))
            if B in seen: continue
            orb={tuple(sorted(f[i] for i in B)) for f in stab}
            seen.update(orb); B=min(orb)
            hit={F for F in H if F!=T and any(sub(i,F) for i in B)}
            common={}
            for S in tuple(hit)+B:
                U=S&T
                common[U]=common.get(U,255)&(S&~T)
            if not all(common.values()): continue
            d=np.array([sum(any(sub(i|j,F) for F in H) for j in B) for i in I],dtype=np.int32)
            ix=np.flatnonzero((base-10*len(B)+X@d<0)&np.all((X<=9)|(d==0),axis=1))
            perms={tuple(I.index(f[i]) for i in I) for f in stab if tuple(sorted(f[i] for i in B))==B}
            ixset=set(ix.tolist())
            seenx=set()
            for k in ix:
                v=xs[k]
                if v in seenx: continue
                seenx.update(tuple(v[j] for j in perm) for perm in perms)
                yield [sum(1<<ids[j] for j in B),*v]

# Generate every maximal disjoint packing on each interval, including
# nontrivial lower endpoints. Intersections of inequalities are propagated
# in *both* directions (e.g. big c can force an exterior height-1 line).
rows=set()
def row(terms):
    v=[0]*69; bound=0
    for s,n in terms:
        if s==255: bound-=13*n
        elif s in ids: v[ids[s]]+=n
    rr=tuple((j,w) for j,w in enumerate(v) if w)
    if rr: rows.add((bound,rr))
for U in flats:
    for G in flats:
        if G==U or not sub(U,G): continue
        atom=[S for S in flats if S!=U and S!=G and sub(U,S) and sub(S,G)]
        if not atom: continue
        # Include all maximal packings. Unused singleton points of zero
        # height in [empty,G] do not need to be listed.
        atom=[s for s in atom if s not in p]
        def pack(start,taken,A):
            if A and not any(not (taken&(s^U)) for s in atom):
                row([(s,1) for s in A]+[(U,1-len(A)),(G,-1)])
            for j in range(start,len(atom)):
                s=atom[j]
                if not taken&(s^U): pack(j+1,taken|(s^U),A+[s])
        pack(0,0,[])
# Cheap fractional point cuts: half of three planes, completed with
# half or full singleton demands whenever their residual capacity permits.
frac=set()
for q in p:
    for A in combinations([F for F in H if F&q],3):
        cover={s:sum(bool(s&F) for F in A) for s in p if s!=q}
        if max(cover.values())>2: continue
        if not all((i&j)!=q for i,j in combinations(A,2)): continue
        terms=[(ids[F],1) for F in A]+[(ids[q|s],2-n) for s,n in cover.items() if n<2]
        frac.add((26,tuple(sorted(terms))))

cpp=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <vector>
#include <numeric>
#include <climits>
using namespace std;
struct Row { int k,n; int j[12],w[12]; };
vector<Row> R[2];
int T,tm,nI,maskL[28],maskH[41],ii[28],ib[6],B,req;
int grp[41],cop[28],k[28]; vector<int> hs[28],ls[41],gs[6];
using A=array<int,69>;
int cube(int n){return n*n*n;}
bool prop(A& lo,A& hi,int mode){
 for(;;){
  bool ch=false;
  for(int z=0;z<=mode;z++)for(const Row&r:R[z]){
   int slack=r.k;
   for(int a=0;a<r.n;a++){int j=r.j[a],w=r.w[a];slack-=w*(w>0?lo[j]:hi[j]);}
   if(slack<0)return false;
   for(int a=0;a<r.n;a++){int j=r.j[a],w=r.w[a];
    if(w>0){int h=lo[j]+slack/w;if(h<hi[j]){hi[j]=h;ch=true;}}
    else{int l=hi[j]-slack/(-w);if(l>lo[j]){lo[j]=l;ch=true;}}
   }
  }
  if(!ch)return true;
 }
}
// Exact per-plane attainable (coupon,volume) increments once line heights
// are fixed. If a binary exterior height is still free, majorize its
// positive b^2*c cross term at the current upper bound on c. Thus a
// rejection is exact even at a partially assigned node.
int vmax(const A& lo,const A& hi){
 int v=cube(13),w[41]={};
 for(int j=0;j<28;j++){
  int sc=0;for(int f:hs[j]){sc+=hi[28+f];w[f]+=3*lo[j]*lo[j];}
  int mx=INT_MIN;
  for(int t=lo[j];t<=hi[j];t++)
   mx=max(mx,t*t*(-39-2*(k[j]-1)*t+3*sc));
  v+=mx-3*lo[j]*lo[j]*sc;
 }
 auto val=[&](int f,int c){return w[f]*c-cube(c);};
 for(int f=0;f<41;f++)if(grp[f]<0){
  int best=INT_MIN;
  for(int c=lo[28+f];c<=hi[28+f];c++)best=max(best,val(f,c));
  v+=best;
 }
 const int neg=-1000000;
 int dp[70],nn[70]; fill(dp,dp+req+1,neg);dp[0]=v;
 for(int u=0;u<nI;u++){
  int b=ib[u], a0=neg,a1=neg;
  // Sum g<=2 on [internal line,E]: distribute at most two units.
  int mn=0,base=0,inc1[8],inc2[8],room[8],t=0,oldcoupon=0;
  for(int f:gs[u]){
   int l=max(b,lo[28+f]), h=hi[28+f];
   if(l>h)return neg;
   mn+=l-b;oldcoupon|=(l-b==2);
   base+=val(f,l);room[t]=h-l;
   inc1[t]=val(f,l+1)-val(f,l);inc2[t]=val(f,l+2)-val(f,l);
   t++;
  }
  if(mn>2)return neg;
  (oldcoupon?a1:a0)=base;
  if(mn<2){
   for(int j=0;j<t;j++)if(room[j]){
    int f=gs[u][j],gain=base+inc1[j];
    if(max(b,lo[28+f])==b+1)a1=max(a1,gain);else a0=max(a0,gain);
    if(mn==0){
     if(room[j]>=2)a1=max(a1,base+inc2[j]);
     for(int h=0;h<j;h++)if(room[h])a0=max(a0,gain+inc1[h]);
    }
   }
  }
  fill(nn,nn+req+1,neg);
  for(int i=0;i<=req;i++)if(dp[i]>neg){
   if(a0>neg)nn[i]=max(nn[i],dp[i]+a0);
   int y=min(req,i+b);
   if(a1>neg)nn[y]=max(nn[y],dp[i]+a1);
  }
  copy(nn,nn+req+1,dp);
 }
 return dp[req];
}
long long nroot=0,npack=0,njoint=0,nfrac=0,unres=0,leaf=0,nodes=0;
int maxbound=-1000000,example[69],exP,exV;
const int CAP=2000;
int fuel;
bool search(A lo,A hi,bool top=false){
 if(!top){
  if(!prop(lo,hi,1)||vmax(lo,hi)<1)return false;
 }
 if(--fuel<0)return true;
 int j=-1,score=-1;
 for(int i=0;i<69;i++)if(hi[i]>lo[i]){
  int s;
  if(i>=28){int g=grp[i-28];s=(g>=0?35+4*ib[g]:0)+(hi[i]-lo[i]);}
  else s=25+k[i];
  if(s>score){j=i;score=s;}
 }
 if(j<0){
  leaf++;
  if(leaf==1){
   copy(lo.begin(),lo.end(),example);
   exV=vmax(lo,hi);int coupon=0;
   for(int u=0;u<nI;u++)for(int f:gs[u])if(lo[28+f]==ib[u]+2)coupon+=ib[u];
   int pc=55-10*__builtin_popcount((unsigned)B);
   for(int u=0;u<nI;u++){int b=ib[u];pc-=b*(b-1)/2;
    for(int f:gs[u])for(int j:ls[f])if(B>>j&1)pc+=b;}
   exP=pc-coupon;
  }
  return true;
 }
 int old=hi[j];hi[j]=lo[j];
 if(search(lo,hi))return true;
 lo[j]++;hi[j]=old;return search(lo,hi);
}
int main(){
 if(scanf("%d%d",&T,&tm)!=2)return 2;
 fill(ii,ii+28,-1);fill(grp,grp+41,-1);
 for(int j=0;j<28;j++){scanf("%d",maskL+j);if((maskL[j]&T)==maskL[j])ii[j]=nI++;}
 for(int f=0;f<41;f++){
  scanf("%d",maskH+f);
  for(int j=0;j<28;j++)if((maskH[f]&maskL[j])==maskL[j]){
   hs[j].push_back(f);ls[f].push_back(j);k[j]++;
   if(maskH[f]!=T && ii[j]>=0){grp[f]=ii[j];gs[ii[j]].push_back(f);}
  }
 }
 for(int z=0;z<2;z++){
  int n;scanf("%d",&n);R[z].resize(n);
  for(auto&r:R[z]){scanf("%d%d",&r.k,&r.n);if(r.n>12)return 3;
   for(int a=0;a<r.n;a++)scanf("%d%d",r.j+a,r.w+a);}
 }
 auto begin=chrono::steady_clock::now(); double dfssec=0;
 while(scanf("%d",&B)==1){
  nroot++;A lo{},hi{};int pc=55-10*__builtin_popcount((unsigned)B);
  for(int u=0;u<nI;u++){scanf("%d",ib+u);int b=ib[u];pc-=b*(b-1)/2;
   for(int f:gs[u])for(int j:ls[f])if(B>>j&1)pc+=b;}
  req=max(0,pc+1);if(req>66)continue;
  for(int j=0;j<28;j++){
   if(ii[j]>=0)lo[j]=hi[j]=ib[ii[j]];
   else if(B>>j&1)lo[j]=hi[j]=2;else hi[j]=1;
  }
  for(int f=0;f<41;f++){
   int u=grp[f],b=u>=0?ib[u]:0;
   if(maskH[f]==T){lo[28+f]=hi[28+f]=tm;continue;}
   lo[28+f]=b;hi[28+f]=min(tm,b+2);
   for(int j:ls[f])if(B>>j&1)lo[28+f]=b+2;
  }
  if(!prop(lo,hi,0))continue;npack++;
  if(vmax(lo,hi)<1)continue;njoint++;
  if(!prop(lo,hi,1))continue;
  int vb=vmax(lo,hi);if(vb<1)continue;nfrac++;maxbound=max(maxbound,vb);
  if(dfssec<8 && !leaf){
   auto st=chrono::steady_clock::now();
   fuel=CAP;bool unresolved=search(lo,hi,true);nodes+=CAP-max(fuel,0);
   unres+=unresolved;
   dfssec+=chrono::duration<double>(chrono::steady_clock::now()-st).count();
  }else unres++;
 }
 printf("roots=%lld pack=%lld joint=%lld fracJoint=%lld maxBound=%d dfsNodes=%lld unresolved=%lld packLeaves=%lld\n",
  nroot,npack,njoint,nfrac,maxbound,nodes,unres,leaf);
 if(leaf){
  printf("first relaxed leaf V=%d P=%d ordered heights:",exV,exP);
  for(int a:example)printf(" %d",a);puts("");
 }
}
'''
with TemporaryDirectory() as td:
    path=Path(td)
    (path/"s.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17",str(path/"s.cpp"),"-o",str(path/"s")],check=True)
    rr=[]
    for block in (rows,frac):
        rr.append(str(len(block)))
        for k,r in sorted(block,key=lambda v:len(v[1])):
            rr.append(" ".join(map(str,[k,len(r),*(n for term in r for n in term)])))
    shared="\n".join([" ".join(map(str,L))," ".join(map(str,H)),*rr])+"\n"
    print("packing & fractional rows",len(rows),len(frac),flush=True)
    for name in ("123","124","135","2468","1256"):
        T=mask(name)
        data=f"{T} 11\n"+shared+"\n".join(" ".join(map(str,v)) for v in instances(T))+"\n"
        res=subprocess.run([str(path/"s")],input=data,text=True,capture_output=True,check=True)
        print(name,res.stdout.strip(),flush=True)
```
