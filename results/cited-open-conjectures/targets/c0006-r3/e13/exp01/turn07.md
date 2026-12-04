```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import os, shutil, subprocess, tempfile

# Verify the reverse rank test against literal ordered embeddings on
# every ordered blue graph on five vertices (including asymmetric ones).
def rank_test(g,n,q):
    r=[min(q//2-1,i,n-1-i) for i in range(n)]
    for j in range(n):
        c=min(q//2,j,n-j)
        for i in reversed(range(j)):
            if (i,j) in g:
                r[i],c=min(r[i],c-1),min(r[i],c)
                if r[i]<0: return False
    return True

for n in [5]:
    edges=list(combinations(range(n),2))
    for mask in range(1<<len(edges)):
        g={e for k,e in enumerate(edges) if mask>>k&1}
        for q in (2,4):
            def copy(T):
                walk=[T[h//2] if h%2==0 else T[-1-h//2] for h in range(len(T))]
                return all(tuple(sorted(e)) in g for e in zip(walk,walk[1:]))
            assert rank_test(g,n,q)==(not any(copy(T) for T in combinations(range(n),q+1)))
print("reverse rank vs literal embeddings: 2048 agreements",flush=True)

src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using A=array<int8_t,48>;
using M=uint64_t;
struct Cut { M left[9]{},right[9]{}; signed char cost=-1; };
vector<Cut> tab;
int q,n,t,D,capC[48],capR[48],w[48],x[8],orig[8],step[8],adj[8][8],N[8];
int um[64],vm[64],nb,cl[64],cn[64],nc;
M cover[8]{},oldLeft[48][9]{};
long long nodes, lattice;
bool timed,hit;
string witness;
chrono::steady_clock::time_point deadline;

int dp(){
 int l[48][48]={},r[48][48]={},ans=1;
 for(int i=n-1;i>=0;i--){
  r[i][i]=l[i][i]=1;
  for(int j=i+1;j<n;j++){
   l[i][j]=l[i][j-1];r[i][j]=r[i+1][j];
   if(adj[w[i]][w[j]]){
    l[i][j]=max(l[i][j],1+r[i+1][j]);
    r[i][j]=max(r[i][j],1+l[i][j-1]);
   }
  }
  ans=max(ans,l[i][n-1]);
 }
 return ans;
}

int counts[256];
// Min suffix loss is computed in the count lattice. It charges only
// slots belonging to suffix vertices, disjoint from the prefix losses.
void prep(){
 int states=1;
 for(int a=0;a<8;a++){step[a]=states;states*=orig[a]+1;}
 tab.assign(states,Cut{});lattice=states;
 int total[256]={},ds[8];
 for(int m=1;m<256;m++)total[m]=total[m&(m-1)]+orig[__builtin_ctz(m)];
 for(int a=0;a<8;a++)ds[a]=total[N[a]];
 for(int id=0;id<states;id++){
  int v[8],f=0;
  for(int a=0;a<8;a++){v[a]=(id/step[a])%(orig[a]+1);f+=v[a];}
  int j=n-f;Cut &z=tab[id];
  for(int m=1;m<256;m++)counts[m]=counts[m&(m-1)]+v[__builtin_ctz(m)];
  bool ok=true;
  // A suffix clique F and p common neighbours in the prefix force
  // |F|+min(p,|F|+1) vertices; for a prefix clique the offset is zero.
  for(int b=0;b<nc && ok;b++){
   int u=cl[b],v=cn[b],F=counts[u],P=total[u]-F;
   if(F+min(total[v]-counts[v],F+1)>q || P+min(counts[v],P)>q)ok=false;
  }
  int cross=0;
  for(int a=0;a<8;a++)cross+=(orig[a]-v[a])*counts[N[a]];
  if(j>t && f>=t && cross>t*f+(t-1)*(j-t))ok=false;
  if(!ok){z.cost=100;continue;}
  int val=id==0?0:100;
  for(int a=0;a<8;a++)if(v[a]){
   int out=counts[N[a]]-1,in=ds[a]-1-out;
   val=min(val,(int)tab[id-step[a]].cost+max(0,capC[j]-in)+max(0,capR[j]-out));
  }
  z.cost=val;
  if(val>D)continue;
  for(int b=0;b<nb;b++){
   int f=counts[vm[b]],p=total[um[b]]-counts[um[b]];
   if(p>t && f>=t){z.cost=100;break;}
   if(p)z.left[min(p,t)-1]|=M(1)<<b;
   if(f)z.right[min(f,t)-1]|=M(1)<<b;
  }
  for(int h=t-2;h>=0;h--){z.left[h]|=z.left[h+1];z.right[h]|=z.right[h+1];}
 }
}

void dfs(int j,int id,const A &row,int spent){
 if(hit||timed)return;
 nodes++;
 if((nodes&8191)==0 && chrono::steady_clock::now()>=deadline){timed=true;return;}
 const Cut &cut=tab[id];
 int s0=spent+cut.cost;
 if(s0>D)return;
 if(j==n){
  if(dp()>q){cerr<<"false rank hit"<<endl;exit(2);}
  hit=true;witness="";for(int i=0;i<n;i++)witness+=char(48+w[i]);return;
 }
 int future[8]={};
 for(int a=0;a<8;a++)for(int b=0;b<8;b++)future[a]+=adj[a][b]*x[b];
 for(int i=0;i<j;i++){
  int r=row[i];
  s0+=max(0,r-future[w[i]]);
  if(s0>D || (oldLeft[i][r]&cut.right[r]))return;
 }
 for(int a=0;a<8;a++)if(x[a]){
  const Cut &next=tab[id-step[a]];
  if(spent+next.cost>D)continue;
  if(!j){
   bool canonical=true;
   for(int z=0;z<8;z++)for(int d:{1,-1}){
    bool sym=true;
    for(int u=0;u<8;u++)if(orig[u]!=orig[(z+d*u+8)%8])sym=false;
    if(sym && (z+d*a+8)%8<a)canonical=false;
   }
   if(!canonical)continue;
  }
  A rr=row;
  int c=capC[j],s=spent,lim=D-next.cost;
  bool ok=true;
  for(int i=j-1;i>=0;i--)if(adj[w[i]][a]){
   int r=rr[i],r0=min(r,c-1),c0=min(c,r);
   if(r0<0){ok=false;break;}
   s+=r-r0+c-c0-1;
   if(s>lim){ok=false;break;}
   rr[i]=r0;c=c0;
  }
  if(!ok || s+c>lim)continue;
  rr[j]=capR[j];
  for(int h=0;h<t;h++)oldLeft[j][h]=cut.left[h]&cover[a];
  w[j]=a;x[a]--;dfs(j+1,id-step[a],rr,s+c);x[a]++;
  if(hit||timed)return;
 }
}
int main(){
 for(int a=0;a<8;a++)for(int b=0;b<8;b++){
  adj[a][b]=min(abs(a-b),8-abs(a-b))<=2;
  if(adj[a][b])N[a]|=1<<b;
 }
 for(int m=1;m<256;m++){
  int v=255,u=255;
  for(int a=0;a<8;a++)if(m>>a&1)v&=N[a];
  for(int a=0;a<8;a++)if(v>>a&1)u&=N[a];
  if(v && u==m){
   if(nb>=64)return 3;
   for(int a=0;a<8;a++)if(m>>a&1)cover[a]|=M(1)<<nb;
   um[nb]=m;vm[nb++]=v;
  }
  if((m&v)==m){cl[nc]=m;cn[nc++]=v;}
 }
 int ms;
 while(cin>>q>>ms){
  n=0;t=q/2;
  for(int i=0;i<8;i++){cin>>x[i];orig[i]=x[i];n+=x[i];}
  int m=0,total=0;
  for(int i=0;i<8;i++){
   m+=x[i]*(x[i]-1)/2;
   for(int j=0;j<i;j++)m+=adj[i][j]*x[i]*x[j];
  }
  for(int i=0;i<n;i++){
   capC[i]=min({t,i,n-i});capR[i]=min({t-1,i,n-1-i});
   total+=capC[i]+capR[i];
  }
  D=total-m;nodes=0;hit=timed=false;prep();
  auto start=chrono::steady_clock::now();
  deadline=start+chrono::milliseconds(ms);
  A zero{};dfs(0,(int)lattice-1,zero,0);
  cout<<(hit?"HIT":(timed?"TIMEOUT":"EXCLUDED"))<<" D="<<D<<" nodes="<<nodes
      <<" ms="<<chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now()-start).count();
  if(hit)cout<<" word="<<witness<<" score="<<dp();
  cout<<endl;
 }
}
'''

def profiles(q):
    n=5*q//2
    P=[]
    for h in combinations_with_replacement(range(8),q//2):
        s=tuple(h.count(i) for i in range(8))
        if max(s)==len(h) or s!=min(tuple(s[(a+d*i)%8] for i in range(8))
                                    for a in range(8) for d in (-1,1)):continue
        x=tuple(3*q-n-s[i]-s[(i+3)%8]-s[(i+6)%8] for i in range(8))
        w=[a for a in range(8) for _ in range(x[a])]
        m=sum((a-b)%8 in (0,1,2,6,7) for a,b in combinations(w,2))
        if m<=sum(n-h for h in range(1,q)):P.append((s,x))
    return sorted(P,key=lambda y:(sum(v*v for v in y[0]),
        max(abs(8*sum(y[0][(i+j)%8] for j in range(k))-k*sum(y[0]))
            for i in range(8) for k in range(1,8)),y[0]))

def verify(w,q,x):
    w=list(map(int,w)); n=len(w)
    blue=lambda i,j:(w[i]-w[j])%8 in (0,1,2,6,7)
    assert n==5*q//2 and tuple(w.count(i) for i in range(8))==x
    triangles=sum(not(blue(i,j) or blue(i,k) or blue(j,k)) for i,j,k in combinations(range(n),3))
    L=[[1]*n for _ in w];R=[[1]*n for _ in w]
    for h in range(1,n):
        for i in range(n-h):
            j=i+h
            L[i][j]=max(L[i][j-1],1+R[i+1][j] if blue(i,j) else 1)
            R[i][j]=max(R[i+1][j],1+L[i][j-1] if blue(i,j) else 1)
    val=max(row[-1] for row in L)
    assert val<=q and triangles==0
    print("INDEPENDENT CERTIFICATE",n,val,triangles,flush=True)

P=profiles(12)
todo=[8,9,11,13,14,15,26,28,31,35,36,42,44,45,46,48,51,52,58,59,62,63,64,65,68,73,77,78,79,80]
with tempfile.TemporaryDirectory() as td:
    exe=os.path.join(td,"rank")
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17","-x","c++","-","-o",exe],
                   input=src,text=True,check=True)
    stats=Counter()
    for i in todo:
        s,x=P[i]
        out=subprocess.run([exe],input=" ".join(map(str,(12,7300,*x)))+"\n",
                           text=True,capture_output=True,check=True).stdout.strip()
        status=out.split()[0]; stats[status]+=1
        print(i,"s="+''.join(map(str,s)),out,flush=True)
        if status=="HIT":
            verify(out.split(" word=")[1].split()[0],12,x)
            break
    print("SUMMARY",dict(stats))
```
