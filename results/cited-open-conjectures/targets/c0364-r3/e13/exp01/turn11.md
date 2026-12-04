```python
import itertools, subprocess, shutil, tempfile
from pathlib import Path
import numpy as np
import sympy as sp

# For the two surviving support-four patterns, find the actual minimum
# normalized outer size, not merely the optimum subject to prescribed tight
# rows. Also minimize the base count independently of outer size. Negation
# is tested separately; triangle symmetries preserve the base count.
V=[(i,j) for i in range(9) for j in range(9-i)]
I=[v for v in V if min(*v,8-sum(v))>0]
D=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def nbr(v):
    return {(v[0]+a,v[1]+b) for a,b in D}&set(V)
E=[(v,w) for v in V for w in sorted(nbr(v)) if v<w and len(nbr(v)&nbr(w))==2]
R=np.array([[int(p in (v,w))-int(p in nbr(v)&nbr(w)) for p in V] for v,w in E])
A=R[:,[V.index(v) for v in I]]
Q=[]
for i,j in I:
    e=[E.index(tuple(sorted(((i,j),(i+a,j+b))))) for a,b in D]
    Q.append([e[z] for z in (0,3,4,1,2,5)])
eye=np.eye(len(V),dtype=int)
paths=[[(i,0) for i in range(9)],[(8-i,i) for i in range(9)],[(0,i) for i in range(9)]]
B=[np.diff(eye[[V.index(v) for v in path]],axis=0) for path in paths]
lin=np.vstack((eye[0],B[0][-1],B[1][-1]))
ind=list(sp.Matrix(np.vstack((lin,R))).T.rref()[1])
M=sp.Matrix(np.vstack((lin,R))[ind])
mi=M.inv()
assert all(x.q==1 for x in mi)
F=np.zeros((45,84),dtype=int)
F[:,[a-3 for a in ind[3:]]]=np.array(mi[:,3:],dtype=int)
assert np.all(lin@F==0)
weights=[]
perms=list(itertools.permutations(range(3)))
def pi(v,p):
    x=(*v,8-sum(v))
    return (x[p[0]],x[p[1]])
for p in perms:
    wt=np.zeros(84,dtype=int)
    for path in paths[:2]:
        for k in range(1,8):
            v=pi(path[k],p)
            for e in E:
                if v in e:
                    wt[E.index(e)]+=k
    weights.append(wt)
    boundary=sum((k*(eye[V.index(pi(path[k],p))]*2-eye[V.index(pi(path[k-1],p))]
                       -eye[V.index(pi(path[k+1],p))]) for path in paths[:2] for k in range(1,8)))
    assert np.all(wt@R==boundary)
def init(x):
    return '{'+','.join(init(t) if isinstance(t,(np.ndarray,list)) else str(int(t)) for t in x)+'}'

src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
using namespace std;
using Z=long long;using U=uint64_t;
constexpr int N=21,M=84,P=2147483647,inf=10000000;
int A[M][N]=@A@,Q[N][6]=@Q@,W[6][M]=@W@;
using Iv=array<int,M>;using Xv=array<int,N>;
using Clock=chrono::steady_clock;auto start=Clock::now();
double sec(){return chrono::duration<double>(Clock::now()-start).count();}
struct Bits{
 U a=0,b=0;
 void add(int i){if(i<64)a|=U(1)<<i;else b|=U(1)<<(i-64);}
 bool has(int i)const{return i<64?(a>>i&1):(b>>(i-64)&1);}
 bool operator==(Bits x)const{return a==x.a&&b==x.b;}
};
struct Row{int n=0,j[4],c[4];}rw[M];
int inv(int k){
 if(k==1||k==P-1)return k;
 Z x=k,y=1;for(int e=P-2;e;e/=2,x=x*x%P)if(e&1)y=y*x%P;return y;
}
// Basis rows record their linear combination of selected ORIGINAL rows
// in the upper 21 columns. Nonpivot rows mark fundamental circuits.
// A coloop has to stay tight in every rank-21 subset.
struct Cache{Bits z,forced;int rk=0;}cache[1<<16];
int coloops(Bits z,Bits& forced){
 U h=z.a^(z.b*0x9e3779b97f4a7c15ull);h^=h>>31;h*=0xbf58476d1ce4e5b9ull;
 auto &mem=cache[(h^(h>>32))&65535];
 if(mem.rk&&mem.z==z){forced=mem.forced;return mem.rk;}
 int bas[N][2*N]={},at[N]={},rank=0;unsigned movable=0;
 for(int k=0;k<2;k++)for(U s=k?z.b:z.a;s;s&=s-1){
  int i=64*k+__builtin_ctzll(s),x[2*N]={};auto &r=rw[i];
  for(int t=0;t<r.n;t++)x[r.j[t]]=r.c[t]>0?1:P-1;
  bool dep=true;
  for(int j=0;j<N;j++)if(x[j]){
   if(!bas[j][j]){
    at[j]=i;x[N+j]=1;int f=inv(x[j]);
    for(int l=j;l<2*N;l++)if(x[l])bas[j][l]=Z(x[l])*f%P;
    rank++;dep=false;break;
   }
   int f=x[j];for(int l=j;l<2*N;l++)if(bas[j][l]){
    x[l]-=int(Z(f)*bas[j][l]%P);if(x[l]<0)x[l]+=P;
   }
  }
  if(dep)for(int j=0;j<N;j++)if(x[N+j])movable|=1u<<j;
 }
 forced={};if(rank==N)for(int j=0;j<N;j++)if(!(movable>>j&1))forced.add(at[j]);
 mem={z,forced,rank==N?1:-1};return mem.rk;
}
Iv ar;int mode,best,bestrot;Iv bestb;int hits,calls,wanted;Xv wit[32];
void offsets(const Iv&s,Xv l,Xv u){
 if(hits>=wanted||++calls>4000)return;
 for(bool again=true;again;){
  again=false;
  for(int i=0;i<M;i++){
   auto&r=rw[i];int mx=s[i];
   for(int t=0;t<r.n;t++)mx+=r.c[t]>0?u[r.j[t]]:-l[r.j[t]];
   if(mx<0)return;
   for(int t=0;t<r.n;t++){
    int j=r.j[t];
    if(r.c[t]>0&&l[j]<u[j]-mx){l[j]=u[j]-mx;again=true;}
    if(r.c[t]<0&&u[j]>l[j]+mx){u[j]=l[j]+mx;again=true;}
   }
  }
 }
 int t=-1;for(int j=0;j<N;j++)if(l[j]<u[j]&&(t<0||u[j]-l[j]<u[t]-l[t]))t=j;
 if(t<0){
  for(int i=0;i<M;i++){int v=s[i];for(int j=0;j<N;j++)v+=A[i][j]*l[j];if(v<0)abort();}
  for(int a=0;a<hits;a++)if(wit[a]==l)abort();
  wit[hits++]=l;return;
 }
 int b=u[t];for(int v=l[t];v<=b&&hits<wanted&&calls<=4000;v++){l[t]=u[t]=v;offsets(s,l,u);}
}
bool many(const Iv&b,int n,int low,int high){
 Iv s;for(int i=0;i<M;i++){if((b[i]-ar[i])%3)abort();s[i]=(b[i]-ar[i])/3;}
 Xv l,u;l.fill(low);u.fill(high);hits=calls=0;wanted=n;offsets(s,l,u);
 return hits==wanted;
}
Z nodes,rl,bl,vl,open,real;
double deadline;
// In size mode the objective is min over six normalized orientations.
// In count mode "goal" is a lower-bound target; failure to find that
// many offsets at an actual balanced node is printed for an exact LR count.
void walk(Iv b,Xv l,Xv u,int dep){
 if(++nodes>1500000||dep>130||sec()>deadline){open++;return;}
 Bits previous;bool first=true;
 for(int round=0;;round++){
  if(round>120){open++;return;}
  bool fixed=false;
  for(int it=0;it<M;it++){
   bool change=false;
   for(int j=0;j<N;j++)if(l[j]!=-inf||u[j]!=inf)for(int t=0;t<6;t+=2){
    int a=Q[j][t],e=Q[j][t+1];
    if(l[j]!=-inf&&b[a]<b[e]+l[j]){b[a]=b[e]+l[j];change=true;}
    if(u[j]!=inf&&b[e]<b[a]-u[j]){b[e]=b[a]-u[j];change=true;}
    if(b[a]>100000||b[e]>100000){open++;return;}
   }
   if(!change){fixed=true;break;}
  }
  if(!fixed){bl++;return;}
  Bits z;for(int i=0;i<M;i++)if(!b[i])z.add(i);
  if(!first&&z==previous)break;
  first=false;previous=z;Bits f;
  if(coloops(z,f)<0){rl++;return;}
  for(int j=0;j<N;j++)for(int t=0;t<6;t+=2){
   int a=Q[j][t],e=Q[j][t+1];
   if(f.has(a))u[j]=min(u[j],-b[e]);
   if(f.has(e))l[j]=max(l[j],b[a]);
   if(l[j]>u[j]){bl++;return;}
  }
 }
 int obj=inf,rot=-1;
 for(int g=0;g<6;g++){int a=0;for(int i=0;i<M;i++)a+=W[g][i]*b[i];if(a<obj){obj=a;rot=g;}}
 if(!mode&&obj>=best){vl++;return;}
 if(mode&&(many(b,best,0,1)||many(b,best,-1,2))){vl++;return;}
 int score=-1,bj=-1,bp=0;
 for(int j=0;j<N;j++){
  int v[3];for(int t=0;t<3;t++)v[t]=b[Q[j][2*t]]-b[Q[j][2*t+1]];
  int low=min({v[0],v[1],v[2]}),up=max({v[0],v[1],v[2]});
  if(low==up)continue;
  if((up-low)%3)abort();
  for(int p:{low,up-3,low+3*((up-low)/6),v[1],v[1]-3})if(p>=low&&p<up){
   int a=0,e=0,g=0,h=0;
   for(int t=0;t<3;t++)if(v[t]>p){a+=!b[Q[j][2*t+1]];g+=min(4,(v[t]-p)/3);}
    else{e+=!b[Q[j][2*t]];h+=min(4,(p+3-v[t])/3);}
   int z=1000*min(a,e)+100*(a+e)+10*min(g,h)+g+h;
   if(z>score){score=z;bj=j;bp=p;}
  }
 }
 if(bj<0){
  real++;
  if(!mode){best=obj;bestb=b;bestrot=rot;return;}
  if(many(b,best,-3,4)){vl++;return;}
  if(real<=30){printf("FIBER ");for(int a:b)printf(" %d",a);puts("");}
  open++;return;
 }
 if(bp<l[bj]||bp+3>u[bj])abort();
 Xv v=u;v[bj]=bp;walk(b,l,v,dep+1);l[bj]=bp+3;walk(b,l,u,dep+1);
}
int main(){
 for(int i=0;i<M;i++)for(int j=0;j<N;j++)if(A[i][j]){
  auto&r=rw[i];int t=r.n++;r.j[t]=j;r.c[t]=A[i][j];
 }
 for(auto pair: {array<int,2>{2434,128},array<int,2>{4868,256}})for(int sign=0;sign<2;sign++){
  int S=pair[0],T=sign?(S^pair[1]):pair[1];Iv base;
  for(int i=0;i<M;i++){
   ar[i]=0;for(int j=0;j<N;j++)if(S>>j&1)ar[i]+=A[i][j]*(1+int(T>>j&1));
   base[i]=(ar[i]%3+3)%3;
  }
  for(int goal:{0,6,5,4}){
   mode=goal!=0;best=goal?goal:3*70;bestrot=-1;
   nodes=rl=bl=vl=open=real=0;Xv l,u;l.fill(-inf);u.fill(inf);
   deadline=sec()+(goal==0?20:10);printf("MASK %d %d GOAL %d\n",S,T,goal);
   walk(base,l,u,0);
   printf("RESULT best_or_target=%d nodes=%lld leaves(rank,balance,bound)=%lld,%lld,%lld balanced_examined=%lld open=%lld\n",
          best,nodes,rl,bl,vl,real,open);
   if(!mode&&bestrot>=0){printf("OPT %d",bestrot);for(int a:bestb)printf(" %d",a);puts("");}
   fflush(stdout);
   if(mode&&!open)break;
  }
 }
}
'''.replace('@A@',init(A)).replace('@Q@',init(Q)).replace('@W@',init(weights))
from functools import lru_cache
def count(lam,mu,nu):
    @lru_cache(None)
    def row(i,used,prev):
        if i==8:
            return int(used==mu)
        w=nu[i]-lam[i]
        off=lam[i-1]-lam[i] if i else w
        a=[0]*8
        def put(k,left):
            if k<0:
                return row(i+1,tuple(x+y for x,y in zip(used,a)),tuple(a)) if not left else 0
            if left>off+sum(prev[:k]):
                return 0
            cap=min(left,mu[k]-used[k],used[k-1]-used[k] if k else left)
            z=0
            for u in range(max(0,left-off-sum(prev[:k-1])) if k else left,cap+1):
                a[k]=u
                z+=put(k-1,left-u)
            return z
        return put(i,w)
    return row(0,(0,)*8,(0,)*8)
def reconstruct(b,g,S,T):
    b=np.array(b)
    r=np.array([1+((T>>I.index(v))&1) if v in I and ((S>>I.index(v))&1) else 0 for v in V])
    s=(b-R@r)//3
    Y=F@s
    H=3*Y+r
    assert np.all(R@H==b) and np.all(lin@Y==0)
    H=H[[V.index(pi(v,perms[g])) for v in V]]
    H-=H[0]
    a=int(B[0][-1]@H)
    c=int(B[1][-1]@H)+a
    H-=np.array([a*i+c*j for i,j in V])
    assert np.all(lin@H==0)
    parts=[tuple(map(int,Bt@H//3)) for Bt in B]
    assert all(not np.any(Bt@H%3) for Bt in B)
    assert all(min(p)>=0 and all(x>=y for x,y in zip(p,p[1:])) for p in parts)
    t=np.flatnonzero(R@H==0)
    sel=t[list(sp.Matrix(A[t]).T.rref()[1])]
    assert len(sel)==21 and np.min(R@H)>=0 and np.any(H%3)
    print("triple",parts,"N",sum(parts[2]),"exact C(1)",count(*parts),
          "interior H",H[[V.index(v) for v in I]].tolist(),
          "minor",sel.tolist(),"det",sp.Matrix(A[sel]).det(),flush=True)
with tempfile.TemporaryDirectory(prefix='hive_sharp_') as work:
    exe=str(Path(work)/'run')
    cc=shutil.which('g++') or shutil.which('clang++')
    b=subprocess.run([cc,'-x','c++','-','-std=c++17','-O3','-march=native','-o',exe],
                     input=src,text=True,capture_output=True,timeout=32)
    if b.returncode:
        print(b.stderr[:3000])
    else:
        ans=subprocess.run([exe],capture_output=True,text=True,timeout=223,check=True)
        seen=set()
        for line in ans.stdout.splitlines():
            p=line.split()
            if p[0]=='MASK':
                S,T=int(p[1]),int(p[2])
                print(line)
            elif p[0] in ('OPT','FIBER'):
                g=int(p[1]) if p[0]=='OPT' else 0
                b=tuple(map(int,p[2:] if p[0]=='OPT' else p[1:]))
                if (b,g) not in seen:
                    seen.add((b,g))
                    reconstruct(b,g,S,T)
            else:
                print(line,flush=True)
```
