```python
import itertools, shutil, subprocess, tempfile
from pathlib import Path
from collections import Counter

# Fix the actual deficits before searching incidences. The deficit of each
# ordinary vertex is at least that of its pentagon representative. Every
# pentagon in the completion must have deficit sum at least B (at n=25).
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdlib>
#include <iostream>
using namespace std;
using Clock=chrono::steady_clock;
const int n=25,D=10,ALL=(1<<25)-1;
int t[5],anc[6],e,B,typ[n],first[5],base[n],delta[n],deg[n],o,exc;
long long profiles,nodes,leaves; bool timed;
Clock::time_point deadline;
int pc(int m){return __builtin_popcount(m);}
int id(int m){return __builtin_ctz(m);}
#define EACH(i,m) for(int _q##i=(m),i;_q##i&&((i=id(_q##i)),true);_q##i&=_q##i-1)
bool near(int i,int j){return (i-j+5)%5==1||(i-j+5)%5==4;}
struct G{array<int,n>M{},P{};};
bool alter(G &g,int x,int y,bool blue,bool &changed){
 int a=1<<x,b=1<<y;
 if(blue){
   if(!(g.P[x]&b))return false;
   if(!(g.M[x]&b)){g.M[x]|=b;g.M[y]|=a;changed=true;}
 }else{
   if(g.M[x]&b)return false;
   if(g.P[x]&b){g.P[x]^=b;g.P[y]^=a;changed=true;}
 }
 return true;
}
bool independent(const G &g,int c,int k){
 if(k==0)return true;
 while(pc(c)>=k){
   int i=id(c);c&=c-1;
   if(independent(g,c&~g.P[i],k-1))return true;
 }
 return false;
}
int lessmask[12];
bool propagate(G &g){
 bool ch;
 do{
   ch=false;
   for(int i=0;i<n;i++){
     int m=pc(g.M[i]),p=pc(g.P[i]);
     if(m>deg[i]||p<deg[i])return false;
     if(m==deg[i]||p==deg[i]){
       EACH(j,g.P[i]^g.M[i])if(!alter(g,i,j,p==deg[i],ch))return false;
     }
   }
   for(int i=0;i<n;i++)for(int j=0;j<i;j++){
     int bit=1<<j;
     if((g.P[i]&bit)&&((g.M[i]&g.M[j])||pc(g.P[i]|g.P[j])<deg[i]+deg[j]))
        if(!alter(g,i,j,false,ch))return false;
     if(g.M[i]&bit)continue;
     int shared=g.P[i]&g.P[j];
     if(!shared){if(!alter(g,i,j,true,ch))return false;}
     else if(!(g.P[i]&bit)&&!(shared&(shared-1))){
       int k=id(shared);
       if(!alter(g,i,k,true,ch)||!alter(g,j,k,true,ch))return false;
     }
   }
   // The middle three vertices of a forced four-edge path are j,i,k.
   // If its closing edge would produce a pentagon of cost < B, it is red.
   for(int i=0;i<n;i++)if(delta[i]<B){
     EACH(j,g.M[i]){
       EACH(k,g.M[i]&((1<<j)-1)){
         int b=B-delta[i]-delta[j]-delta[k];if(b<=0)continue;
         EACH(x,g.M[j]&~(1<<i)&lessmask[b]){
           int ymask=g.M[k]&~((1<<i)|(1<<x))&lessmask[b-delta[x]]&g.P[x];
           EACH(y,ymask)if(!alter(g,x,y,false,ch))return false;
         }
       }
     }
   }
   // Equal-degree nondistinguished vertices in a type can be sorted
   // by their exceptional neighborhood masks.
   for(int i=1;i<o;i++)if(typ[i]==typ[i-1]&&i-1!=first[typ[i]]&&delta[i]==delta[i-1])
     if((g.M[i-1]&exc)>(g.P[i]&exc))return false;
 }while(ch);
 return !independent(g,ALL,D+1);
}
void dfs(G g){
 if(timed)return;
 if((++nodes&2047)==0&&Clock::now()>deadline){timed=true;return;}
 if(!propagate(g))return;
 int x=-1,y=-1,best=100000;
 for(int i=o;i<n;i++) {
   EACH(j,(g.P[i]^g.M[i])&((1<<i)-1)){
     int s=min(pc(g.P[i])-deg[i],deg[i]-pc(g.M[i]))*
           min(pc(g.P[j])-deg[j],deg[j]-pc(g.M[j]));
     if(s<best){best=s;x=i;y=j;}
   }
 }
 if(x<0){
   // Saturation determines every remaining ordinary pair: two consecutive
   // types have no possible common ordinary neighbor.
   bool ch=false;
   for(int i=0;i<o;i++)for(int j=0;j<i;j++)if(near(typ[i],typ[j])){
     bool b=!(g.M[i]&g.M[j]&exc);
     if(!alter(g,i,j,b,ch))return;
   }
   if(!propagate(g))return;
   leaves++;if(leaves<=3){
     cout<<"MODEL "<<e<<" "<<B<<" adjacency:";
     for(int i=0;i<n;i++)cout<<" "<<g.M[i];cout<<endl;
   }
   return;
 }
 bool ch=false;G h=g;alter(h,x,y,true,ch);dfs(h);
 alter(g,x,y,false,ch);dfs(g);
}
void profile(int i,int spare,const G &g){
 if(timed)return;
 if(i==n){
   if(spare%2)return; // actual total deficit must be even
   profiles++;
   for(int j=0;j<n;j++)deg[j]=D-delta[j];
   for(int b=1;b<=B;b++){
     lessmask[b]=0;for(int j=0;j<n;j++)if(delta[j]<b)lessmask[b]|=1<<j;
   }
   dfs(g);return;
 }
 int lo=base[i],hi=lo+spare;
 if(i<o){
   if(i==first[typ[i]])hi=lo;
   else if(i-1>first[typ[i]])lo=max(lo,delta[i-1]);
 }else if(i>o&&anc[i-o]==anc[i-o-1])lo=max(lo,delta[i-1]);
 for(int d=lo;d<=hi&&!timed;d++){delta[i]=d;profile(i+1,spare-(d-base[i]),g);}
}
void run(double seconds){
 o=n-e;exc=ALL^((1<<o)-1);int v=0,cost=0;G g;
 for(int i=0;i<5;i++){
   first[i]=v;
   int h=count(anc,anc+e,i);
   for(int j=0;j<t[i];j++){typ[v]=i;base[v]=D-t[(i+1)%5]-t[(i+4)%5]-h;
     cost+=base[v++];}
 }
 for(int i=o;i<n;i++){typ[i]=5;base[i]=0;}
 for(int i=0;i<n;i++)for(int j=0;j<i;j++){
   bool m=false,p=true;
   if(i<o){
     p=near(typ[i],typ[j]);m=p&&(i==first[typ[i]]||j==first[typ[j]]);
   }else if(j<o){
     int a=anc[i-o];
     if(j==first[typ[j]])p=m=(a==typ[j]);
     else p=a<0||!near(a,typ[j]);
   }else p=anc[i-o]<0||anc[i-o]!=anc[j-o];
   if(p){g.P[i]|=1<<j;g.P[j]|=1<<i;}
   if(m){g.M[i]|=1<<j;g.M[j]|=1<<i;}
 }
 deadline=Clock::now()+chrono::milliseconds(int(1000*seconds));
 timed=false;nodes=profiles=leaves=0;
 profile(0,10-cost,g);
 cout<<"S "<<e<<" "<<B<<" "<<(timed?"OPEN":"DONE")<<" "<<profiles<<" "<<nodes<<" "<<leaves<<endl;
}
int main(){double sec;while(cin>>e>>B>>sec){
 for(int&i:t)cin>>i;for(int i=0;i<e;i++)cin>>anc[i];run(sec);}}
'''
def comps(n,k):
    if k==1:
        yield (n,)
    else:
        for i in range(1,n-k+2):
            for r in comps(n-i,k-1):yield (i,)+r
P=[tuple((r+d*i)%5 for i in range(5)) for d in (-1,1) for r in range(5)]
def jobs():
    for e in (3,4,5):
        for t in comps(25-e,5):
            nt=[t[(i+1)%5]+t[(i-1)%5] for i in range(5)]
            if max(nt)>10 or t!=min(tuple(t[i] for i in p) for p in P):continue
            stab=[p for p in P if tuple(t[i] for i in p)==t]
            for a in itertools.combinations_with_replacement(range(-1,5),e):
                B=e+a.count(-1);h=tuple(a.count(i) for i in range(5))
                if B>5 or h!=min(tuple(h[i] for i in p) for p in stab):continue
                d=[10-nt[i]-h[i] for i in range(5)]
                if min(d)>=0 and sum(x*y for x,y in zip(t,d))<=10:
                    yield (e,B,t,a)
with tempfile.TemporaryDirectory() as tmp:
    f=Path(tmp)/"s.cpp";f.write_text(src);exe=Path(tmp)/"s"
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",str(f),"-o",str(exe)],check=True)
    js=list(jobs()); totals=Counter();opened=[];models=[]
    for e in (3,4,5):
        batch=[j for j in js if j[0]==e]
        # Per-skeleton limit, not a run-length restriction on vertex orders.
        lines=[" ".join(map(str,[e,B,0.64,*t,*a])) for _,B,t,a in batch]
        out=subprocess.run([str(exe)],input="\n".join(lines)+"\n",text=True,
                           stdout=subprocess.PIPE,check=True).stdout.splitlines()
        idx=0
        for line in out:
            if line.startswith("MODEL"):
                if len(models)<8:models.append((batch[idx],line))
                continue
            _,_,B,status,p,v,l=line.split();B=int(B)
            totals[e,B,status]+=1
            totals[e,B,"profiles"]+=int(p);totals[e,B,"nodes"]+=int(v)
            totals[e,B,"models"]+=int(l)
            if status=="OPEN":opened.append(batch[idx])
            idx+=1
        assert idx==len(batch)
        print("stage",e,sorted((k,val) for k,val in totals.items() if k[0]==e),flush=True)
    print("open skeletons",opened[:30],"of",len(opened))
    print("example models",models)
```
