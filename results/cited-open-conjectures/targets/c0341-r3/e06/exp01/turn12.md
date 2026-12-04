```python
import itertools as it
import shutil
import subprocess
import tempfile
from pathlib import Path
import networkx as nx

G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
auts = [[ix[tuple(sorted((f[u],f[v])))] for u,v in E]
        for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
cycles = []
def walk(s,path):
    for w in G[path[-1]]:
        if w==s and len(path)>=3 and path[1]<path[-1]:
            cycles.append(tuple(ix[tuple(sorted(e))] for e in zip(path,path[1:]+(s,))))
        elif w>s and w not in path and len(path)<7:
            walk(s,path+(w,))
for v in G:
    walk(v,(v,))
def pats(n,left=7,ls=()):
    if not n:
        if sum(ls)%2:
            yield tuple((9-z)//2 if z%2 else z//2 for z in ls)
        return
    for z in range(1,left-n+2):
        yield from pats(n-1,left-z,ls+(z,))
pat = {h:list(pats(h)) for h in range(3,8)}
short = [(cy,p) for cy in cycles for p in pat[len(cy)]]
odd = [sum(1<<e for e in cy) for cy in cycles if len(cy)%2]

# Bit-parallel suffix enumeration. Each of the <=243 suffix assignments
# has its own exact validity bit, and an integral coloring covers a bit
# rectangle across the prefix and suffix. Also count labeled profiles using
# skeleton orbit sizes, not an assumption of trivial stabilizers.
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using U=uint32_t;using V=uint64_t;
struct Bits{
 V w[4]{};
 bool any()const{return w[0]||w[1]||w[2]||w[3];}
 int size()const{return __builtin_popcountll(w[0])+__builtin_popcountll(w[1])
                     +__builtin_popcountll(w[2])+__builtin_popcountll(w[3]);}
 void drop(Bits b){for(int i=0;i<4;i++)w[i]&=~b.w[i];}
 void meet(Bits b){for(int i=0;i<4;i++)w[i]&=b.w[i];}
 int first()const{for(int i=0;i<4;i++)if(w[i])return 64*i+__builtin_ctzll(w[i]);abort();}
};
struct Clause{int h,e[7],p[7];};
struct Rule{int a=-1,b=-1,pa=0,pb=0;Bits ban;};
struct Box{array<U,3> yes{};Bits suffix;};
vector<V> seen(1<<24);
U im[120][3][1024];vector<U> closing[30];
int EU[30],EV[30],P[30],dom[30],rankE[30],ord[30],npre,nvar,ns,deg[30];
int spec[243][5],A[35],split[35],bad[35],distM[35][35],at[12];
int adj[12][5],degree[12];
V comp[5][35],full=(V(1)<<35)-1;
vector<Clause> clauses;
Bits avail[30][4],initial;
vector<Rule> rule[30][4];vector<Box> boxes;
long long sk,sklab,profiles,proflab,csp,fail,leaves;
int t,orbit;bool timeout=false;
chrono::steady_clock::time_point start;
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
bool color(int used,int sp,array<V,12> d){
 if(used==4095)return true;
 int v=-1,sz=99;
 for(int u=0;u<12;u++)if(!(used>>u&1)){
   int q=__builtin_popcountll(d[u]);if(q<sz){v=u;sz=q;}
 }
 V a=d[v];while(a){
   int z=__builtin_ctzll(a);a&=a-1;if(bad[z]&~sp)continue;
   auto f=d;bool ok=true;at[v]=z;
   for(int h=0;h<5;h++){
     int e=adj[v][h],u=EU[e]^EV[e]^v;if(used>>u&1)continue;
     f[u]&=comp[P[e]][z];if(!f[u]){ok=false;break;}
   }
   if(ok && color(used|(1<<v),sp|split[z],f))return true;
 }return false;
}
void solveLeaf(Bits valid,array<U,3> levels){
 ++leaves;long long cnt=valid.size();profiles+=cnt;proflab+=cnt*orbit;
 for(auto i=boxes.rbegin();i!=boxes.rend()&&valid.any();++i)
   if(!(levels[0]&~i->yes[0])&&!(levels[1]&~i->yes[1])&&!(levels[2]&~i->yes[2]))
     valid.drop(i->suffix);
 while(valid.any()){
   int id=valid.first();for(int j=npre;j<nvar;j++)P[ord[j]]=spec[id][j-npre];
   array<V,12> d;d.fill(full);++csp;
   if(!color(0,0,d)){
     if(++fail<=6){cout<<"INTEGRAL FAILURE lex p ";for(int p:P)cout<<p;cout<<endl;}
     valid.w[id>>6]&=~(V(1)<<(id&63));continue;
   }
   Box b;b.suffix=initial;
   for(int e=0;e<30;e++){
     int x=distM[at[EU[e]]][at[EV[e]]];
     if(x<P[e]-1||x>P[e])abort();
     if(P[e]==4)continue;
     for(int q=1;q<=3;q++)if(q-1<=x && x<=q)b.yes[q-1]|=U(1)<<e;
     else if(rankE[e]>=npre)b.suffix.drop(avail[e][q]);
   }
   if(!(b.suffix.w[id>>6]>>(id&63)&1))abort();
   valid.drop(b.suffix);boxes.push_back(b);
 }
}
void prefixes(int j,Bits valid,array<U,3> levels){
 if(j==npre){solveLeaf(valid,levels);return;}
 int e=ord[j];
 for(int p=1;p<=3;p++)if(dom[e]>>p&1){
   auto v=valid;
   for(auto &r:rule[e][p])
     if((r.a<0||P[r.a]==r.pa)&&(r.b<0||P[r.b]==r.pb)){
       v.drop(r.ban);if(!v.any())break;
     }
   if(v.any()){auto l=levels;l[p-1]|=U(1)<<e;P[e]=p;prefixes(j+1,v,l);}
 }
}
void check(U units){
 nvar=0;boxes.clear();
 for(int e=0;e<30;e++){
   bool fixed=units>>e&1;P[e]=fixed?4:0;dom[e]=fixed?16:14;deg[e]=0;rankE[e]=-1;
   if(!fixed)ord[nvar++]=e;
   for(int p=1;p<=3;p++){rule[e][p].clear();avail[e][p]={};}
 }
 vector<Clause> qs;
 for(auto &c:clauses){
   Clause q{};bool ok=true;
   for(int i=0;i<c.h;i++){
     int e=c.e[i],p=c.p[i];if(!(dom[e]>>p&1)){ok=false;break;}
     if(P[e]!=4){q.e[q.h]=e;q.p[q.h++]=p;}
   }
   if(!ok)continue;
   if(!q.h)return;
   if(q.h==1){dom[q.e[0]]&=~(1<<q.p[0]);if(!dom[q.e[0]])return;}
   else{if(q.h>3)abort();qs.push_back(q);}
 }
 for(auto &q:qs)for(int j=0;j<q.h;j++)deg[q.e[j]]++;
 sort(ord,ord+nvar,[](int i,int j){
   int a=__builtin_popcount(dom[i]),b=__builtin_popcount(dom[j]);
   if(a!=b)return a<b;if(deg[i]!=deg[j])return deg[i]>deg[j];return i<j;
 });
 for(int j=0;j<nvar;j++)rankE[ord[j]]=j;
 npre=nvar-5;ns=1;initial={};
 for(int h=0;h<5;h++){
   int e=ord[npre+h],old=ns;ns=0;
   int qs[3],nq=0;for(int p=1;p<=3;p++)if(dom[e]>>p&1)qs[nq++]=p;
   for(int a=nq-1;a>=0;a--)for(int j=0;j<old;j++){
     int id=a*old+j;if(a)for(int u=0;u<h;u++)spec[id][u]=spec[j][u];
     spec[id][h]=qs[a];
   }ns=old*nq;
 }
 for(int id=0;id<ns;id++){
   V bit=V(1)<<(id&63);initial.w[id>>6]|=bit;
   for(int h=0;h<5;h++)avail[ord[npre+h]][spec[id][h]].w[id>>6]|=bit;
 }
 for(auto q:qs){
   bool ok=true;for(int j=0;j<q.h;j++)if(!(dom[q.e[j]]>>q.p[j]&1))ok=false;
   if(!ok)continue;
   Bits ban=initial;int ix[3],nx=0;
   for(int j=0;j<q.h;j++)if(rankE[q.e[j]]>=npre)ban.meet(avail[q.e[j]][q.p[j]]);
     else ix[nx++]=j;
   if(!nx){initial.drop(ban);continue;}
   sort(ix,ix+nx,[&](int a,int b){return rankE[q.e[a]]<rankE[q.e[b]];});
   Rule r;r.ban=ban;
   if(nx>=2){r.a=q.e[ix[0]];r.pa=q.p[ix[0]];}
   if(nx==3){r.b=q.e[ix[1]];r.pb=q.p[ix[1]];}
   int i=ix[nx-1];rule[q.e[i]][q.p[i]].push_back(r);
 }
 if(initial.any())prefixes(0,initial,{});
}
void enumerate(int j,U x,int count){
 if(timeout || count+30-j<t || count>t)return;
 if(count==t){
   if(seen[x>>6]>>(x&63)&1)return;
   orbit=0;
   for(int a=0;a<120;a++){
     U z=im[a][0][x&1023]|im[a][1][(x>>10)&1023]|im[a][2][x>>20];
     V bit=V(1)<<(z&63);if(!(seen[z>>6]&bit)){seen[z>>6]|=bit;++orbit;}
   }
   ++sk;sklab+=orbit;check(x);
   if(!(sk&511)&&sec()>244)timeout=true;
   return;
 }
 enumerate(j+1,x,count);
 for(U c:closing[j])if((x&c)==c)return;
 enumerate(j+1,x|(U(1)<<j),count+1);
}
int main(){
 for(int e=0;e<30;e++){
   cin>>EU[e]>>EV[e];adj[EU[e]][degree[EU[e]]++]=e;adj[EV[e]][degree[EV[e]]++]=e;
 }
 for(int a=0;a<120;a++){int perm[30];for(int&v:perm)cin>>v;
   for(int q=0;q<3;q++)for(int j=1;j<1024;j++)
   im[a][q][j]=im[a][q][j&(j-1)]|(U(1)<<perm[10*q+__builtin_ctz(j)]);}
 int nc;cin>>nc;while(nc--){U x;cin>>x;int j=31-__builtin_clz(x);closing[j].push_back(x^(U(1)<<j));}
 cin>>nc;while(nc--){Clause c{};cin>>c.h;for(int j=0;j<c.h;j++)cin>>c.e[j]>>c.p[j];clauses.push_back(c);}
 int nm=0;for(int a=0;a<128;a++)if(__builtin_popcount((unsigned)a)==3)A[nm++]=a;
 for(int i=0;i<35;i++){
   int h=0,z=A[i];for(int a=0;a<7;a++)for(int b=a+1;b<7;b++,h++){
     if(((z>>a)^(z>>b))&1)split[i]|=1<<h;if(!(z>>a&1)&&(z>>b&1))bad[i]|=1<<h;
   }
   for(int j=0;j<35;j++){
     int d=distM[i][j]=__builtin_popcount((unsigned)(z^A[j]))/2;
     for(int p=1;p<=4;p++)if(p-1<=d&&d<=p)comp[p][i]|=V(1)<<j;
   }
 }
 start=chrono::steady_clock::now();
 for(int s:{17,11,10,9}){
   t=s;sk=sklab=profiles=proflab=csp=fail=leaves=0;
   enumerate(0,0,0);
   cout<<(timeout?"PARTIAL":"EXHAUSTIVE")<<" units="<<t<<" skeleton_orbits="<<sk
       <<" labeled_skeletons="<<sklab<<" eligible_profiles_on_reps="<<profiles
       <<" eligible_labeled="<<proflab<<" feasible_prefixes="<<leaves
       <<" exact_CSPs="<<csp<<" integral_failures="<<fail<<" seconds="<<sec()<<endl;
   if(t==17 && (sk!=575 || profiles!=1139))abort();
   if(timeout||fail)break;
 }
}'''
data="\n".join([" ".join(map(str,e)) for e in E]+[" ".join(map(str,a)) for a in auts]+
               [str(len(odd)),*map(str,odd),str(len(short))]+
               [str(len(c))+" "+" ".join(f"{e} {p}" for e,p in zip(c,s)) for c,s in short])
with tempfile.TemporaryDirectory() as d:
    p=Path(d)
    (p/"batch.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or shutil.which("clang++"),"-O3","-std=c++17",
                    str(p/"batch.cpp"),"-o",str(p/"batch")],check=True)
    subprocess.run([str(p/"batch")],input=data,text=True,check=True)
```
