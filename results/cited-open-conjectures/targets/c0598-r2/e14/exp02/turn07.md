```python
from pathlib import Path
import tempfile, subprocess, shutil, itertools
import networkx as nx

def hard(q):
    s=(1<<len(q))-1
    while s&(s-1):
        for v in range(len(q)):
            if not (s>>v&1): continue
            b=(q[v]|1<<v)&s
            if any(u!=v and (b>>u&1) and not(b&~(q[u]|1<<u)) for u in range(len(q))):
                s^=1<<v
                break
        else: return True
    return False

rows=[]
for G in nx.graph_atlas_g():
    n=len(G)
    if not 4<=n<=7 or not nx.is_connected(G): continue
    q=tuple(sum(1<<j for j in G[i]) for i in range(n))
    if not hard(q): continue
    if any(sorted(sum(bool(q[v]>>u&1) for u in vs) for v in vs)==[1,1,2,2,2,2]
           and nx.is_connected(G.subgraph(vs)) for vs in itertools.combinations(range(n),6)): continue
    rows.append((n,max(x.bit_count() for x in q),sum(x.bit_count() for x in q),q))
rows.sort()
print("connected P6-free nondismantlable robber components by order:",
      {n:sum(r[0]==n for r in rows) for n in range(4,8)},flush=True)

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <vector>
using namespace std;
using M=unsigned;using V=vector<int>;using LL=long long;
#define EACH(i,m) for(M _##i=(m),i;_##i&&((i=__builtin_ctz(_##i)),true);_##i&=_##i-1)
int pc(M m){return __builtin_popcount(m);}
struct G{
 int n=0; M a[24]={};
 void edge(int i,int j){a[i]|=1u<<j;a[j]|=1u<<i;}
 void add(M t){int j=n++;EACH(i,t)edge(i,j);}
 bool path(int i,M av,int l,int*p)const{
  *p=i;if(!l)return true;
  EACH(j,a[i]&av)if(path(j,av&~a[i],l-1,p+1))return true;
  return false;
 }
 bool p6(int*p)const{
  for(int i=0;i<n;i++)if(path(i,((1u<<n)-1)^(1u<<i),5,p))return true;return false;
 }
 bool p6()const{int p[6];return p6(p);}
};
G X;int c,C,g,h,w;M H;
V legal;vector<array<unsigned char,128>> aut;
int er[128],sameR[128][128],crossR[128][128],bad1[128],bad2[128][128];
using Clock=chrono::steady_clock;
Clock::time_point deadline,endall;
long long visits=0;
void tick(){if(((++visits)&4095)==0&&Clock::now()>deadline)throw 1;}
bool mobile(const G&q){
 // Both roots stay fixed; every move outside X is fatal for the robber.
 M N[24],W[24],Z[24];
 for(int i=0;i<q.n;i++){N[i]=q.a[i]|1u<<i;W[i]=N[i]&C;}
 for(;;){for(int i=0;i<q.n;i++){if(W[i]==(M)C)return true;Z[i]=er[W[i]];}
  bool ch=false;
  for(int i=0;i<q.n;i++){M z=W[i];EACH(k,N[i])z|=Z[k];if(z!=W[i])ch=true;W[i]=z;}
  if(!ch)return false;
 }
}
bool release2(const G&q){
 // The opposite root stays fixed; an undominated exit from X loses immediately.
 int n=q.n,r0=n-1; M N[24],W[24][24],Z[24][24],U[24][24],E[24][24];
 for(int i=0;i<n;i++)N[i]=q.a[i]|1u<<i;
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){
  M m=N[i]|N[j],z=0;W[i][j]=m&C;
  for(int r=0;r<c;r++)if(!(X.a[r]&0u) && !(q.a[r]&~C&~m))z|=1u<<r;
  E[i][j]=z;
 }
 for(;;){
  if(W[r0][r0]==(M)C)return true;
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)Z[i][j]=er[W[i][j]]&E[i][j];
  for(int i=0;i<n;i++)for(int j=0;j<n;j++){M z=0;EACH(k,N[i])z|=Z[k][j];U[i][j]=z;}
  bool ch=false;
  for(int i=0;i<n;i++)for(int j=i;j<n;j++){M z=W[i][j];EACH(k,N[j])z|=U[i][k];
   if(z!=W[i][j])ch=true;W[i][j]=W[j][i]=z;}
  if(!ch)return false;
 }
}
bool release3(const G&q){
 int n=q.n;M N[24];static M W[24][24][24],E[24][24][24],Z[24][24][24],U[24][24][24],Y[24][24][24];
 for(int i=0;i<n;i++)N[i]=q.a[i]|1u<<i;
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++){
  M m=N[i]|N[j]|N[k],z=0;W[i][j][k]=m&C;
  for(int r=0;r<c;r++)if(!(q.a[r]&~C&~m))z|=1u<<r;E[i][j][k]=z;
 }
 for(;;){
  for(int i=0;i<n;i++)if(W[g][h][i]==(M)C)return true;
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++)Z[i][j][k]=er[W[i][j][k]]&E[i][j][k];
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++){M z=0;EACH(t,N[i])z|=Z[t][j][k];U[i][j][k]=z;}
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++){M z=0;EACH(t,N[j])z|=U[i][t][k];Y[i][j][k]=z;}
  bool ch=false;
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++){M z=W[i][j][k];EACH(t,N[k])z|=Y[i][j][t];
   if(z!=W[i][j][k])ch=true;W[i][j][k]=z;}
  if(!ch)return false;
 }
}
G side(const V&x){
 G q=X;int i=0;for(int t:x){M m=t;for(int j=0;j<i;j++)if(sameR[x[j]][t]==2)m|=1u<<(c+j);q.add(m);i++;}
 q.add(((1u<<i)-1)<<c);return q;
}
V stabilizer(const V&x,const V&grp,bool &ok){
 int freq[128]={};for(int t:x)freq[t]++;
 V s;ok=true;
 for(int a:grp){bool eq=true;for(int t=0;t<=C;t++)if(freq[t]!=freq[aut[a][t]]){
   if(freq[t]<freq[aut[a][t]]){ok=false;return {};}eq=false;break;
  }if(eq)s.push_back(a);}
 return s;
}
bool capok(const G&q){
 for(int i=0;i<q.n;i++)if(pc(q.a[i])>7||((H>>i&1)&&pc(q.a[i]&H)>6))return false;
 return true;
}
LL pairct[2],mct[2],leaves[2],remaining[2],bct;
bool complete(G q,G opt,int sh){
 tick();int p[6];
 if(!q.p6(p)){leaves[sh]++;return !mobile(q)&&!release3(q);}
 for(int i=0;i<6;i++)for(int j=i+2;j<6;j++){
  int x=p[i],y=p[j];if(!(opt.a[x]>>y&1))continue;
  opt.a[x]^=1u<<y;opt.a[y]^=1u<<x;
  G q1=q;q1.edge(x,y);if(capok(q1)&&complete(q1,opt,sh))return true;
 }
 return false;
}
void join(const V&a,const V&b,int sh){
 G q=X;q.add(0);q.add(0);if(sh)q.add((1u<<g)|(1u<<h));
 int a0=q.n,b0=a0+a.size();H=C|(1u<<h);G opt;
 for(int i=0;i<int(a.size()+b.size());i++){
  bool A=i<int(a.size());int t=A?a[i]:b[i-a.size()],v=q.n;
  q.add(t|(1u<<(A?g:h)));if(!A)H|=1u<<v;
  for(int u=a0;u<v;u++){bool ua=u<b0;int t0=ua?a[u-a0]:b[u-b0];
   int e=(ua==A?sameR:crossR)[t0][t];assert(e);if(e==2)q.edge(u,v);if(e==3)opt.edge(u,v);}
  if(sh)opt.edge(w,v);
 }
 assert(capok(q));pairct[sh]++;
 for(int m=0;m<=(sh?C-1:0);m++){
  G q1=q;G o=opt;
  if(sh){
   if(pc(m)>5)continue;EACH(v,m)q1.edge(v,w);
   for(int i=a0;i<q1.n;i++){
    M t=q1.a[i]&C&~m;bool forced=false;
    EACH(v,t)if(X.a[v]&~m&~t)forced=true;
    if(forced)q1.edge(i,w);
   }
  }
  if(!capok(q1))continue;
  mct[sh]++;for(int i=0;i<q1.n;i++)o.a[i]&=~q1.a[i];
  if(complete(q1,o,sh)){
   remaining[sh]++;
   if(remaining[sh]==1){printf("  unresolved projection shared=%d wmask=%d A:",sh,m);
    for(int t:a)printf(" %d",t);printf(" B:");for(int t:b)printf(" %d",t);puts("");fflush(stdout);}
  }
 }
}
struct Search{
 int sh=-1,np=6,cap=6,base[8]={},d[8]={},pet[8]={},ob[8]={};
 V x,b,grp;
 void go(int lo){
  tick();int n=x.size();
  if(n==np){
   if(!x.back())return;
   bool ok;auto st=stabilizer(x,grp,ok);if(!ok)return;
   G q=side(x);if(mobile(q)||release2(q))return;
   if(sh>=0){join(x,b,sh);return;}
   bct++;for(int s:{0,1}){
    Search a;a.b=x;a.sh=s;a.np=7-s;a.cap=7;a.grp=st;
    for(int i=0;i<c;i++)a.base[i]=base[i]+d[i];
    for(int i=0;i<n;i++)a.ob[i]=pet[i];
    a.go(0);
   }return;
  }
  for(int j=lo;j<int(legal.size());j++){
   int m=legal[j],z=1+pc(m);if(z>cap||bad1[m])continue;
   bool ok=true;EACH(v,m)if(base[v]+d[v]>=cap)ok=false;
   if(!ok)continue;
   M req=0,opp=0;
   for(int i=0;i<n;i++){
    int e=sameR[x[i]][m];if(!e||bad2[x[i]][m]){ok=false;break;}
    if(e==2){req|=1u<<i;z++;if(pet[i]>=cap)ok=false;}
   }
   if(!ok)continue;
   for(int i=0;i<int(b.size());i++){
    int e=crossR[b[i]][m];if(!e){ok=false;break;}
    if(e==2){opp|=1u<<i;z++;if(ob[i]>=7)ok=false;}
   }
   if(!ok||z>cap)continue;
   EACH(v,req)pet[v]++;EACH(v,opp)ob[v]++;EACH(v,m)d[v]++;
   x.push_back(m);pet[n]=z;go(j);x.pop_back();
   EACH(v,req)pet[v]--;EACH(v,opp)ob[v]--;EACH(v,m)d[v]--;
  }
 }
};
void setup(){
 C=(1<<c)-1;g=c;h=c+1;w=c+2;legal.clear();aut.clear();
 for(int t=0;t<=C;t++){
  M z=0;for(int r=0;r<c;r++)if(!((X.a[r]|1u<<r)&~t))z|=1u<<r;er[t]=z;
  if(t==C||pc(t)>6)continue;
  G p=X;p.add(t);p.add(1u<<c);if(!p.p6())legal.push_back(t);
 }
 V perm;for(int i=0;i<c;i++)perm.push_back(i);
 do{
  bool ok=true;for(int i=0;i<c&&ok;i++)for(int j=0;j<i;j++)if(((X.a[i]>>j)^(X.a[perm[i]]>>perm[j]))&1){ok=false;break;}
  if(!ok)continue;aut.emplace_back();auto&v=aut.back();
  for(int t=1;t<=C;t++)v[t]=v[t&(t-1)]|(1u<<perm[__builtin_ctz(t)]);
 }while(next_permutation(perm.begin(),perm.end()));
 for(int t:legal){G p=X;p.add(t);p.add(1u<<c);bad1[t]=mobile(p);}
 for(int t:legal)for(int u:legal)if(u>=t){
  int a=0,b=0;for(int e=0;e<2;e++){
   G p=X;p.add(t);p.add(u|(e<<c));G q=p;
   p.add(3u<<c);if(!p.p6())a|=1<<e;
   q.add(1u<<c);q.add(2u<<c);if(!q.p6())b|=1<<e;
  }
  sameR[t][u]=sameR[u][t]=a;crossR[t][u]=crossR[u][t]=b;
  bad2[t][u]=bad2[u][t]=a&&mobile(side(V{t,u}));
 }
}
int main(){
 endall=Clock::now()+chrono::seconds(268);
 int id=0,finished[8]={},skips[8]={},surv[8][2]={};
 LL total[8][2][4]={};
 while(scanf("%d",&c)==1){
  X=G();X.n=c;for(int i=0;i<c;i++)assert(scanf("%u",&X.a[i])==1);
  if(Clock::now()>=endall)break;
  deadline=min(endall,Clock::now()+chrono::seconds(c<=5?35:c==6?6:2));visits=0;
  bct=0;for(int s:{0,1})pairct[s]=mct[s]=leaves[s]=remaining[s]=0;
  setup();Search a;for(int i=0;i<c;i++)a.base[i]=pc(X.a[i]);
  for(int i=0;i<int(aut.size());i++)a.grp.push_back(i);
  bool ok=true;try{a.go(0);}catch(int){ok=false;}
  if(ok){finished[c]++;for(int s:{0,1}){
    surv[c][s]+=remaining[s]!=0;LL z[]={pairct[s],mct[s],leaves[s],remaining[s]};
    for(int i=0;i<4;i++)total[c][s][i]+=z[i];
  }}else skips[c]++;
  if(c<=5||remaining[0]||remaining[1]||((id%40)==0)){
   printf("core id=%d rows",id);for(int i=0;i<c;i++)printf(" %u",X.a[i]);
   printf(" %s B=%lld disjoint/shared pairs=%lld/%lld tested=%lld/%lld P6free-leaves=%lld/%lld unresolved=%lld/%lld\n",
    ok?"complete":"partial",bct,pairct[0],pairct[1],mct[0],mct[1],leaves[0],leaves[1],remaining[0],remaining[1]);fflush(stdout);
  }id++;
 }
 for(int n=4;n<=7;n++)for(int s:{0,1})printf("order %d shared %d fully searched %d timed-out %d cores with unresolved projection %d; completed totals pair-orbits / w-assignments / P6free leaves / surviving assignments: %lld %lld %lld %lld\n",
 n,s,finished[n],skips[n],surv[n][s],total[n][s][0],total[n][s][1],total[n][s][2],total[n][s][3]);
}
'''
src=src.replace("!(X.a[r]&0u) && ","")
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"s.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17","s.cpp","-o","s"],cwd=p,check=True)
    subprocess.run(["./s"],cwd=p,input="".join(" ".join(map(str,(n,*q)))+"\n" for n,_,__,q in rows),text=True,check=True)
```
