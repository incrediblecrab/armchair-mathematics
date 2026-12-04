```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import os, shutil, subprocess, tempfile

# Reverse the exact outside-in path-rank inequalities. For a blue cell
# (i,j), forward ranks obey r'=max(r,c), c'=max(c,r+1).
# Hence upper bounds (R,C) after the cell give upper bounds
# (min(R,C-1),min(C,R)) before it. This lets a left-to-right word DFS
# finish an entire column, not merely the corner between the two ends.
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <iostream>
#include <string>
using namespace std;
using A=array<int,48>;
int q,n,t,D,capC[48],capR[48],w[48],x[8],orig[8],adj[8][8],maskN[8];
int um[256],vm[256],nb;
unsigned long long nodes,pr[8];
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

void dfs(int j,const A &row,int spent){
 if(hit||timed)return;
 nodes++;
 if((nodes&4095)==0 && chrono::steady_clock::now()>=deadline){timed=true;return;}
 if(j==n){
  if(dp()>q){cerr<<"rank verification failed"<<endl;exit(2);}
  hit=true;witness="";
  for(int i=0;i<n;i++)witness+=char(48+w[i]);
  return;
 }
 int future[8]={};
 for(int a=0;a<8;a++)for(int b=0;b<8;b++)future[a]+=adj[a][b]*x[b];

 // If the row still has R units, but only f remaining blue edges,
 // at least R-f must be lost through jumps or unused terminal units.
 int forced=0;
 for(int i=0;i<j;i++)forced+=max(0,row[i]-future[w[i]]);
 if(spent+forced>D){pr[0]++;return;}

 // In the rectangle U x V with all entries blue, the (p+1)st
 // selected row attains rank min(p,#columns). No order assumption
 // on the remaining letters enters this lower bound.
 for(int b=0;b<nb;b++){
  int f=0;
  for(int a=0;a<8;a++)if((vm[b]>>a)&1)f+=x[a];
  if(!f)continue;
  int p=0;
  for(int i=0;i<j;i++)if((um[b]>>w[i])&1){
   if(row[i]<min(p,f)){pr[1]++;return;}
   ++p;
  }
 }

 // In an avoiding order every missing internal edge on the last t
 // positions costs one unit: its earlier row cannot receive its full
 // quota of distinct outgoing edges. For zero deficit those t form
 // a clique. While none is chosen, there must remain a large clique.
 if(D==0 && j<=n-t){
  bool ok=false;
  for(int a=0;a<8;a++)if(x[a]+x[(a+1)%8]+x[(a+2)%8]>=t)ok=true;
  if(!ok){pr[2]++;return;}
 }
 for(int a=0;a<8;a++)if(x[a]){
  if(!j){
   bool canonical=true;
   for(int z=0;z<8;z++)for(int d:{1,-1}){
    bool sym=true;
    for(int u=0;u<8;u++)if(orig[u]!=orig[(z+d*u+8)%8])sym=false;
    if(sym && (z+d*a+8)%8<a)canonical=false;
   }
   if(!canonical)continue;
  }
  if(D==0 && j>n-t){
   bool ok=true;
   for(int i=n-t;i<j;i++)if(!adj[w[i]][a])ok=false;
   if(!ok)continue;
  }
  A rr=row;
  int c=capC[j],s=spent;
  bool ok=true;
  for(int i=j-1;i>=0;i--)if(adj[w[i]][a]){
   int r=rr[i],r0=min(r,c-1),c0=min(c,r);
   if(r0<0){pr[3]++;ok=false;break;}
   s+=r-r0+c-c0-1;
   if(s>D){pr[4]++;ok=false;break;}
   rr[i]=r0;c=c0;
  }
  if(!ok)continue;
  s+=c;
  if(s>D){pr[5]++;continue;}
  rr[j]=capR[j];
  w[j]=a;x[a]--;
  dfs(j+1,rr,s);
  x[a]++;
  if(hit||timed)return;
 }
}
int main(){
 for(int a=0;a<8;a++)for(int b=0;b<8;b++){
  adj[a][b]=(min(abs(a-b),8-abs(a-b))<=2);
  if(adj[a][b])maskN[a]|=1<<b;
 }
 for(int m=1;m<256;m++){
  int v=255,u=255;
  for(int a=0;a<8;a++)if((m>>a)&1)v&=maskN[a];
  for(int a=0;a<8;a++)if((v>>a)&1)u&=maskN[a];
  if(v && u==m){um[nb]=m;vm[nb++]=v;}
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
  D=total-m;nodes=0;fill(pr,pr+8,0);timed=hit=false;
  deadline=chrono::steady_clock::now()+chrono::milliseconds(ms);
  A zero{};dfs(0,zero,0);
  cout<<(hit?"HIT":(timed?"TIMEOUT":"EXCLUDED"))<<" D="<<D<<" nodes="<<nodes;
  if(hit)cout<<" word="<<witness<<" score="<<dp();
  cout<<endl;
 }
}
'''

def profiles(q):
    if q==16: return [((1,)*8,(5,)*8)]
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

with tempfile.TemporaryDirectory() as td:
    exe=os.path.join(td,"reverse")
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17","-x","c++","-","-o",exe],
                   input=src,text=True,check=True)
    stats=Counter(); unresolved={}
    for q,ms in [(6,3500),(8,2000),(16,22000),(10,3400),(12,1700)]:
        unresolved[q]=[]
        for i,(s,x) in enumerate(profiles(q)):
            out=subprocess.run([exe],input=" ".join(map(str,(q,ms,*x)))+"\n",
                               text=True,capture_output=True,check=True).stdout.strip()
            status=out.split()[0];stats[q,status]+=1
            if status=="TIMEOUT":unresolved[q].append(i)
            if q!=12 or i<4 or status=="HIT":
                print(q,i,"s="+''.join(map(str,s)),out,flush=True)
            if status=="HIT":
                verify(out.split(" word=")[1].split()[0],q,x)
                raise SystemExit
        print("q",q,"timeouts",unresolved[q],flush=True)
    print("SUMMARY",dict(stats))
```
