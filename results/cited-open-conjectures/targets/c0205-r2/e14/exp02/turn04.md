```python
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import permutations, combinations
import subprocess, time

# Independent forest generation. Join the two private-cut searches without
# using the paper's fragment-disjointness lemma, then try the actual F.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <set>
#include <vector>
#include <cstdint>
using namespace std;
using A=array<int,6>;
using U=uint64_t;
int bc[64],lb[64],perm[720][64],fac[]={1,1,2,6,24,120,720};
A tr(A a){A t{};for(int i=0;i<6;i++)for(int s=a[i];s;s&=s-1)t[lb[s]]|=1<<i;return t;}
void un(const A&a,int*v){v[0]=0;for(int s=1;s<64;s++)v[s]=v[s&(s-1)]|a[lb[s]];}
int rank6(const A&a){int v[64],d=0;un(a,v);for(int s=1;s<64;s++)d=max(d,bc[s]-bc[v[s]]);return 6-d;}
A canon(A a,int *stab=nullptr){
 A best;best.fill(64);int aut=0;
 for(auto &p:perm){A b;for(int i=0;i<6;i++)b[i]=p[a[i]];sort(b.begin(),b.end());
  if(b==a)aut++;best=min(best,b);}
 if(stab){for(int i=0,j;i<6;i=j){for(j=i+1;j<6&&a[j]==a[i];j++);aut*=fac[j-i];}*stab=aut;}
 return best;
}
bool forest(A a){
 int par[12];for(int i=0;i<12;i++)par[i]=i;
 auto root=[&](int i){while(i!=par[i])i=par[i];return i;};
 for(int i=0;i<6;i++)for(int s=a[i];s;s&=s-1){
  int u=root(i),v=root(lb[s]+6);if(u==v)return false;par[v]=u;
 }return true;
}
struct FH{vector<A> reps;long long labeled=0;int oriented=0;};
void forests(int i,int start,int ties,int left,A&a,FH&f){
 if(i<6){
  for(int m=start;m<64;m++)if(bc[m]<=min(4,left)&&left-bc[m]<=4*(5-i)&&!((m>>1)&~m&ties)){
   a[i]=m;forests(i+1,m,ties&~(m^(m>>1)),left-bc[m],a,f);
  }return;
 }
 if(left||rank6(a)==6||!forest(a))return;
 A t=tr(a);for(int v:t)if(bc[v]>4)return;
 int aut;if(canon(a,&aut)!=a)return;
 f.oriented++;f.labeled+=720*720/aut;
 if(a<=canon(t))f.reps.push_back(a);
}
struct Opt{int I,J,w,u;};
struct Edge{int y,x,off;vector<Opt> q;};
struct Half{A m,deg;vector<U> sig;};
struct Stats{long long halves[2]{},pairs=0,both=0,shared=0,graphs=0,strong=0;int classes=0;};
struct Side{
 A h,t,m{};int ell,ng[64],nt[64],cap[64];
 Side(A a,int l):h(a),t(tr(a)),ell(l){
  un(h,ng);un(t,nt);
  for(int s=1;s<64;s++){
   cap[s]=min(6-bc[s],3-bc[s]+bc[ng[s]]);
   for(int b=s;b;b&=b-1)cap[s]=min(cap[s],1+bc[h[lb[b]]]);
  }
 }
 vector<Half> good;
 vector<Edge> e;
 vector<vector<pair<int,int>>> cheap;
 int words;
 void prepare(vector<Edge> common,bool rev,int nw){
  words=nw;e=common;
  for(auto &v:e){
   if(rev){swap(v.y,v.x);for(auto&q:v.q){swap(q.I,q.J);swap(q.w,q.u);}}
   int d[64];fill_n(d,64,7);
   for(auto q:v.q)d[q.I]=min(d[q.I],q.w);
   cheap.emplace_back();
   for(int s=1;s<64;s++)if(d[s]<7){
    bool dom=false;for(int b=(s-1)&s;b;b=(b-1)&s)if(d[b]<=d[s]){dom=true;break;}
    if(!dom)cheap.back().emplace_back(s,d[s]);
   }
  }
 }
 void gen(int i,int ties){
  if(i<6){
   for(int m0=0;m0<64;m0++)if(bc[m0]==1+bc[h[i]]&&!((m0>>1)&~m0&ties)){
    m[i]=m0;gen(i+1,ties&~(m0^(m0>>1)));
   }return;
  }
  A mt=tr(m),d;int pos=0;
  for(int j=0;j<6;j++){d[j]=bc[mt[j]]-2;if(d[j]<0||d[j]>3)return;if(d[j])pos|=1<<j;}
  if(bc[pos]<3)return;
  int z[64],r[64],deg[64]{};z[0]=r[0]=63;
  for(int s=1;s<64;s++){
   int p=s&(s-1),j=lb[s];z[s]=z[p]&m[j];r[s]=r[p]&mt[j];deg[s]=deg[p]+d[j];
   if(bc[z[s]]>cap[s]||6-bc[r[s]]+deg[s]<bc[s]+3)return;
  }
  for(auto &v:cheap){
   bool ok=false;for(auto [s,w]:v)if(bc[z[s]]>=w){ok=true;break;}if(!ok)return;
  }
  vector<U> sig(words);
  for(auto &v:e){
   bool some=false;int n=0;
   for(auto q:v.q){
    int avail=z[q.I],miss=z[q.I^(1<<v.y)],outside=63^nt[q.J^(1<<v.x)];
    if(bc[avail]>=q.w)for(int w=avail;;w=(w-1)&avail){
     int need=miss&~w;
     if(bc[w]==q.w&&(r[w]&outside)==q.I&&!(need&~pos)&&bc[need]<=min(3*q.u,q.u+ell-3)){
      sig[v.off+n/64]|=U(1)<<(n%64);some=true;break;
     }
     if(!w)break;
    }
    n++;
   }
   if(!some)return;
  }
  good.push_back({m,d,move(sig)});
 }
};
bool check(const A&H,const Half&y,const Half&x,const A&F,Stats& st){
 // Augmented rows: X low, then Y high. Columns: X high, then Y low.
 // Build actual diagonals, not just a rectangular slack test.
 int matchX[6],matchY[6];A xx=tr(x.m);
 auto diag=[](A zero,int *p){
  for(int i=0;i<6;i++)p[i]=i;
  do{bool ok=true;for(int i=0;i<6;i++)if(zero[i]>>p[i]&1){ok=false;break;}if(ok)return true;}
  while(next_permutation(p,p+6));return false;
 };
 assert(diag(xx,matchX)&&diag(y.m,matchY));
 int rows[12]{},t[12]{};
 for(int i=0;i<6;i++)for(int j=0;j<6;j++){
  if(i!=j&&!(xx[i]>>matchX[j]&1))rows[i]|=1<<j;
  if(i!=j&&!(y.m[i]>>matchY[j]&1))rows[i+6]|=1<<(j+6);
  if(F[i]>>matchY[j]&1)rows[i]|=1<<(j+6);
  if(H[i]>>matchX[j]&1)rows[i+6]|=1<<j;
 }
 for(int i=0;i<12;i++)for(int s=rows[i];s;s&=s-1)t[__builtin_ctz(s)]|=1<<i;
 auto reach=[](int start,int alive,int*a){
  int seen=1<<start,front=seen;
  while(front){int v=__builtin_ctz(front);front&=front-1;int add=a[v]&alive&~seen;seen|=add;front|=add;}
  return seen;
 };
 vector<int> alive;for(int s=0;s<4096;s++)if(__builtin_popcount(s)<=2)alive.push_back(4095^s);
 for(int a:alive){int v=__builtin_ctz(a);if(reach(v,a,rows)!=a||reach(v,a,t)!=a)return false;}
 st.strong++;
 for(int i=6;i<12;i++)for(int s=rows[i]&63;s;s&=s-1){
  int bit=s&-s;rows[i]^=bit;bool privateCut=false;
  for(int a:alive)if((a&(1<<i))&&(a&bit)&&!(reach(i,a,rows)&bit)){privateCut=true;break;}
  rows[i]^=bit;if(!privateCut)return false;
 }
 printf("HIT");for(int r:rows)printf(" %d",r);puts("");fflush(stdout);return true;
}
bool completeF(int i,A&F,A col,const A&H,const Half&y,const Half&x,Stats&st){
 if(i==6){if(rank6(F)<3)return false;st.graphs++;return check(H,y,x,F,st);}
 for(int m=0;m<64;m++)if(bc[m]==x.deg[i]){
  A next=col;bool ok=true;for(int j=0;j<6;j++){next[j]-=(m>>j)&1;if(next[j]<0||next[j]>5-i){ok=false;break;}}
  if(ok){F[i]=m;if(completeF(i+1,F,next,H,y,x,st))return true;}
 }return false;
}
bool run(A H,int ell,Stats& st){
 Side y(H,ell),x(tr(H),ell);vector<Edge> e;int ix[6][6];
 for(int i=0;i<6;i++)for(int s=H[i];s;s&=s-1){
  int j=lb[s];ix[i][j]=e.size();e.push_back({i,j,0,{}});
 }
 for(int I=1;I<64;I++)for(int J=1;J<64;J++){
  int hit=y.ng[I]&J;if(bc[hit]!=1)continue;int j=lb[hit],tails=y.t[j]&I;
  if(bc[tails]!=1)continue;
  for(int w=0;w<=y.cap[I];w++){
   int u=10-bc[I]-bc[J]-w;
   if(u>=0&&u<=x.cap[J]&&bc[J]+w>=2&&bc[I]+u>=2)e[ix[lb[tails]][j]].q.push_back({I,J,w,u});
  }
 }
 sort(e.begin(),e.end(),[](auto&a,auto&b){return a.q.size()<b.q.size();});
 int nw=0;for(auto&v:e){if(v.q.empty())return false;v.off=nw;nw+=(v.q.size()+63)/64;}
 y.prepare(e,false,nw);x.prepare(e,true,nw);y.gen(0,31);x.gen(0,31);
 st.halves[0]+=y.good.size();st.halves[1]+=x.good.size();
 st.pairs+=(long long)y.good.size()*x.good.size();st.both+=!y.good.empty()&&!x.good.empty();
 for(auto&a:y.good)for(auto&b:x.good){
  bool ok=true;
  for(auto &v:e){
   bool hit=false;for(unsigned i=0;i<(v.q.size()+63)/64;i++)if(a.sig[v.off+i]&b.sig[v.off+i]){hit=true;break;}
   if(!hit){ok=false;break;}
  }
  if(!ok)continue;st.shared++;A F;if(completeF(0,F,a.deg,H,a,b,st))return true;
 }return false;
}
int main(){
 for(int i=1;i<64;i++){bc[i]=__builtin_popcount(i);lb[i]=__builtin_ctz(i);}
 A p={0,1,2,3,4,5};int n=0;
 do{for(int s=1;s<64;s++)perm[n][s]=perm[n][s&(s-1)]|(1<<p[lb[s]]);n++;}while(next_permutation(p.begin(),p.end()));
 for(int h:{10,11}){
  A a;FH f;forests(0,0,31,h,a,f);
  printf("FORESTS h=%d oriented=%d up_to_reversal=%zu labeled=%lld\n",h,f.oriented,f.reps.size(),f.labeled);fflush(stdout);
  assert(f.oriented==(h==10?359:174)&&f.reps.size()==(h==10?185:92));
  Stats st;
  for(A H:f.reps){if(run(H,h-6,st))return 0;st.classes++;}
  printf("END h=%d classes=%d halves=%lld+%lld classes_with_both=%lld pairs=%lld shared_rectangles=%lld full_F_completions=%lld strong=%lld\n",
    h,st.classes,st.halves[0],st.halves[1],st.both,st.pairs,st.shared,st.graphs,st.strong);fflush(stdout);
 }
}
'''
def certificate(rows):
    out=[{j for j in range(12) if m>>j&1} for m in rows]
    ins=[{i for i in range(12) if j in out[i]} for j in range(12)]
    deg=[(len(ins[i]),len(out[i])) for i in range(12)]
    assert all(i not in out[i] for i in range(12)) and (3,3) not in deg
    deletions=[frozenset(s) for k in range(3) for s in combinations(range(12),k)]
    def reach(i,s,skip=None):
        seen={i}; todo=[i]
        while todo:
            u=todo.pop()
            for v in out[u]-seen-s:
                if (u,v)!=skip:
                    seen.add(v);todo.append(v)
        return seen
    assert all(len(reach(i,s))==12-len(s) for s in deletions for i in range(12) if i not in s)
    print("degree pairs (in,out)",deg,"strong deletion sets",len(deletions))
    for i in range(12):
        print("arc witnesses from",i,[(j,sorted(next(s for s in deletions if i not in s and j not in s and j not in reach(i,s,(i,j))))) for j in sorted(out[i])])

start=time.monotonic()
with TemporaryDirectory() as d:
    p=Path(d); (p/"join.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17",str(p/"join.cpp"),"-o",str(p/"join")],check=True)
    try:
        log=subprocess.run([str(p/"join")],stdout=subprocess.PIPE,timeout=max(1,282-(time.monotonic()-start)),check=True).stdout
    except subprocess.TimeoutExpired as e:
        print("TIME LIMIT; only END lines denote exhaustion");log=e.stdout or b''
    print(log.decode(),end="")
    for line in log.decode().splitlines():
        if line.startswith("HIT "):certificate(list(map(int,line.split()[1:])))
print("seconds",round(time.monotonic()-start,1))
```
