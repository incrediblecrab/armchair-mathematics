```python
import subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U=unsigned;
using V=uint64_t;
using Key=__uint128_t;
using G=array<U,16>;
int pc(U x){return __builtin_popcount(x);}
#define EACH(i,m) for(U left_##i=(m);left_##i;left_##i&=left_##i-1) if(int i=__builtin_ctz(left_##i);true)
U full(int n){return (1u<<n)-1;}
G append(G A,int n,U m){
 EACH(i,m)A[i]|=1u<<n;
 A[n]=m;return A;
}
bool path(const G&A,int i,U av,int len){
 U m=A[i]&av;
 if(len==5)return m;
 EACH(j,m)if(path(A,j,av&~A[i],len+1))return true;
 return false;
}
bool p6(const G&A,int n){
 for(int i=0;i<n;++i)if(path(A,i,full(n)^(1u<<i),1))return true;
 return false;
}
// Canonical key by equitable refinement and exhaustive individualization.
// Swapping twins fixes the rest of the graph, so one twin suffices.
Key canon(const G&A,int n,array<int,16> c={},int nc=1){
 while(true){
  array<V,16> key{};array<int,16> ord{};
  for(int i=0;i<n;++i){
   key[i]=V(c[i])<<(4*n);
   EACH(j,A[i])key[i]+=V(1)<<(4*c[j]);ord[i]=i;
  }
  sort(ord.begin(),ord.begin()+n,[&](int i,int j){return key[i]<key[j];});
  int k=0;
  for(int j=0;j<n;++j){if(j&&key[ord[j]]!=key[ord[j-1]])++k;c[ord[j]]=k;}
  if(++k==nc)break;
  nc=k;
 }
 if(nc==n){
  array<int,16> ord{};
  for(int i=0;i<n;++i)ord[c[i]]=i;
  Key k=0;
  for(int j=1;j<n;++j)for(int i=0;i<j;++i)k=k*2+((A[ord[j]]>>ord[i])&1);
  return k;
 }
 U cls[16]={};
 for(int i=0;i<n;++i)cls[c[i]]|=1u<<i;
 int best=-1;
 for(int k=0;k<nc;++k)if(pc(cls[k])>1&&(best<0||pc(cls[k])<pc(cls[best])))best=k;
 Key key=~Key(0);U done=0;
 EACH(i,cls[best]){
  bool skip=false;
  EACH(j,done)if(!((A[i]^A[j])&~((1u<<i)|(1u<<j)))){skip=true;break;}
  if(skip)continue;
  done|=1u<<i;auto cc=c;cc[i]=nc;key=min(key,canon(A,n,cc,nc+1));
 }
 return key;
}
string g6(const G&A,int n){
 string ans(1,char(63+n));int t=0,k=0;
 for(int j=1;j<n;++j)for(int i=0;i<j;++i){
  t=t*2+((A[i]>>j)&1);if(++k==6){ans+=char(63+t);k=t=0;}
 }
 if(k)ans+=char(63+(t<<(6-k)));return ans;
}
vector<G> generate(int n,int d){
 vector<G> gs(1);
 for(int j=0;j<n;++j){
  set<Key> keys;vector<G> ns;
  for(const G&A:gs){
   U av=full(j);
   for(int i=0;i<j;++i)if(pc(A[i])>=d)av^=1u<<i;
   for(U m=av;;m=(m-1)&av){
    if(pc(m)<=d){
     G B=append(A,j,m);
     if(!p6(B,j+1)&&keys.insert(canon(B,j+1)).second)ns.push_back(B);
    }
    if(!m)break;
   }
  }
  gs.swap(ns);
 }
 return gs;
}
U noncop_components(const G&A,int n){
 U todo=full(n),K=0;
 while(todo){
  U cc=todo&-todo,old;
  do{old=cc;EACH(i,old)cc|=A[i];}while(cc!=old);
  todo&=~cc;U s=cc;
  for(;;){
   bool change=false;
   EACH(i,s){
    U a=A[i]&s;
    EACH(j,a)if(!(a&~(A[j]|(1u<<j)))){s^=1u<<i;change=true;break;}
    if(change)break;
   }
   if(!change)break;
  }
  if(pc(s)>1)K|=cc;
 }
 return K;
}
U one(const G&A,int n,U K,int root){
 U W[16],R[16];
 for(int i=0;i<n;++i)W[i]=K&~(A[i]|(1u<<i));
 while(W[root]){
  for(int i=0;i<n;++i){U t=W[i];EACH(j,W[i])t|=A[j];R[i]=t&K;}
  bool change=false;
  for(int i=0;i<n;++i){U t=W[i]&R[i];EACH(j,A[i])t&=R[j];change|=t!=W[i];W[i]=t;}
  if(!change)break;
 }
 return W[root];
}
bool two(const G&A,int n){
 U K=full(n),W[16][16],R[16][16],Q[16][16],L[2][256]={};
 for(int b=0;b<2;++b)for(int s=1;s<256;++s){
  int i=8*b+__builtin_ctz(s);
  L[b][s]=L[b][s&(s-1)]|(i<n?(A[i]|(1u<<i)):0);
 }
 for(int i=0;i<n;++i)for(int j=0;j<n;++j)W[i][j]=K&~(A[i]|A[j]|(1u<<i)|(1u<<j));
 while(W[0][0]){
  for(int i=0;i<n;++i)for(int j=0;j<n;++j){
   U t=W[i][j];R[i][j]=L[0][t&255]|L[1][t>>8];
  }
  for(int i=0;i<n;++i)for(int j=0;j<n;++j){
   U t=R[i][j];EACH(k,A[i])t&=R[k][j];Q[i][j]=t;
  }
  bool change=false;
  for(int i=0;i<n;++i)for(int j=i;j<n;++j){
   U t=W[i][j]&Q[i][j];EACH(k,A[j])t&=Q[i][k];
   change|=t!=W[i][j];W[i][j]=W[j][i]=t;
  }
  if(!change)break;
 }
 return W[0][0];
}
struct Search{
 int d,b;G B;U K;vector<U> rows;
 vector<vector<int>> edges;
 set<Key> found,tested;unsigned long long nodes[11]={},leaves=0;
 chrono::steady_clock::time_point deadline;bool expired=false;
 bool ff(const G&A){
  for(int i=0;i<14;++i)for(int j=0;j<14;++j)if(i!=j&&!(A[i]&~(A[j]|(1u<<j))))return false;
  return true;
 }
 void visit(const G&A,int dep,int*ids,U common,int lo){
  if(expired)return;
  if((++nodes[dep]&16383)==0&&chrono::steady_clock::now()>deadline){expired=true;return;}
  if(dep==d){
   if(!ff(A))return;
   U cc=1u<<b,prev;do{prev=cc;EACH(i,prev)cc|=A[i];}while(cc!=prev);
   if(cc!=full(14))return;
   ++leaves;Key key=canon(A,14);
   if(!tested.insert(key).second)return;
   if(two(A,14)&&found.insert(key).second)printf("CORE %d %s\n",d,g6(A,14).c_str());
   return;
  }
  int n=b+1+dep;
  U sat=0;for(int i=0;i<n;++i)if(pc(A[i])==d)sat|=1u<<i;
  for(int j=lo;j<(int)rows.size()&&!expired;++j){
   U m=rows[j];if(m&sat)continue;
   U must=0,may=0;bool ok=true;
   for(int t=0;t<dep;++t){
    int a=b+1+t;int e=edges[ids[t]][j];
    if((sat>>a)&1)e&=1;
    if(!e){ok=false;break;}
    if(e&2)may|=1u<<a;
    if(!(e&1))must|=1u<<a;
   }
   if(!ok||pc(m)+1+pc(must)>d)continue;
   U opt=may&~must;
   for(U s=opt;;s=(s-1)&opt){
    if(pc(m)+1+pc(must)+pc(s)<=d){
     G F=append(A,n,m|(1u<<b)|must|s);
     if(dep<=1||!p6(F,n+1)){
      U u=common&one(F,n+1,K,b);
      if(u){ids[dep]=j;visit(F,dep+1,ids,u,j);}
     }
    }
    if(!s||expired)break;
   }
  }
 }
 bool process(const G&A){
  B=A;K=noncop_components(B,b);if(!K)return false;
  for(int i=0;i<b;++i)if(!B[i])return false;
  rows.clear();
  U sat=0;for(int i=0;i<b;++i)if(pc(B[i])>=d)sat|=1u<<i;
  for(U m=1;m<=full(b);++m)if(!(m&sat)&&pc(m)<d){
   G F=append(B,b+1,m|(1u<<b));
   if(!p6(F,b+2)&&one(F,b+2,K,b))rows.push_back(m);
  }
  // Old B-folds can only be broken by a row containing i but not j.
  for(int i=0;i<b;++i)for(int j=0;j<b;++j)if(i!=j&&!(A[i]&~(A[j]|(1u<<j)))){
   bool ok=false;for(U m:rows)if((m>>i&1)&&!(m>>j&1)){ok=true;break;}
   if(!ok)return true;
  }
  int t=rows.size();
  edges.assign(t,vector<int>(t));
  for(int i=0;i<t;++i){
   G F=append(B,b+1,rows[i]|(1u<<b));
   for(int j=i;j<t;++j){
    for(int e=0;e<=1;++e){
     if(e&&max(pc(rows[i]),pc(rows[j]))+2>d)continue;
     G H=append(F,b+2,rows[j]|(1u<<b)|(e<<(b+1)));
     if(!p6(H,b+3)&&one(H,b+3,K,b))edges[i][j]|=1<<e;
    }
   }
  }
  int ids[10];visit(B,0,ids,K,0);return true;
 }
};
int main(){
 setbuf(stdout,nullptr);
 for(int d:{3,4,5}){
  int b=13-d;
  vector<G> gs=generate(b,d);
  printf("d=%d B generated=%zu\n",d,gs.size());
  Search s{};s.d=d;s.b=b;
  s.deadline=chrono::steady_clock::now()+chrono::seconds(d==5?145:34);
  int i=0,eligible=0;
  for(;i<(int)gs.size();++i){
   eligible+=s.process(gs[i]);if(s.expired||chrono::steady_clock::now()>s.deadline)break;
  }
  printf("d=%d completed B=%d/%zu eligible visited=%d leaves=%llu distinct full game tests=%zu cores=%zu nodes:",
         d,i,gs.size(),eligible,s.leaves,s.tested.size(),s.found.size());
  for(int j=0;j<=d;++j)printf(" %llu",s.nodes[j]);puts("");
 }
}
'''
with tempfile.TemporaryDirectory() as t:
    p=Path(t)
    (p/"a.cc").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3",str(p/"a.cc"),"-o",str(p/"a")],check=True)
    subprocess.run([str(p/"a")],check=True,timeout=275)
```
