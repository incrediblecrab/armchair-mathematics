```python
# Exhaust alternative owners, rather than testing only a first SAT model.
# Exact cover columns: wire identities and finite pencils are mandatory;
# red-blue pairs are secondary (at most once). Add the determinant-sign
# equations of each chosen flat immediately, with rollback on backtracking.
import base64,zlib,hashlib,subprocess
from tempfile import TemporaryDirectory
from pathlib import Path
from itertools import accumulate
s=r"""c-ozmZERCz6vz2LPw&ff@7mhZt!d|I)^&B`C1axyHrJ8Wy<%Y$h9EM>kYKVv1_lKbViW~mh*MMsg9V}l`2YfoMiD|n3@!v>bP_ZKAs~Uc1Qd+O2R?Y7d)sa#8iTh<&+q@7bDp<*&Yh%d-lkNrCOBTxyiYEu2^NrjAJM7)B7z;rn;(vATDYVmSYzmEyIj>eE89gs9NM373e_|`gYc<Z+LonZa&6i(#kSKE4rw{Lll2ub8J|oAt6n0Tn%$}%ghFr>Ux32fsummtIo<;Wx-&47pa;=ev?bH%L$E4bqGzByJ+z>Z(tn|CxNVzj>(au6V%cKa#4X&0=@j{aV9W?TTN2YHS9a9AV8Q&*$FPTbQ4^Y{x)kpoY)6IeGL3N8(@z9+mw(LUz#6&$=Kht7(LyMpcxP*!q{6zT713&Cv^P?Jg^656MB|;YF%6nU8*vpxIXu{WmDzAAGt`SWv4j%b1@Yw%=Y?44d+wNY1OY{9JPeQUvU@O>2+iv;wqYY$cB58`Uc7^rZg@_^R(&Wxj#<k{JRaSLZY(N0MxG)gx9J3`K4TqOKFbOX;)1DPqu~$|eO6RjT_Q2g{{vpf3jf06FzBs$KS(e7Dg?>BQmrnn&9dd8cj4KO7w7gsh&1j-;~Q4SQLL;whNgF6)dEjf3(r&w&r}QdO|b`>X+nEsdV(hKN4r_^PPF&P*^<S35&Z_nC1#2J2wp(RVMgmGPof_&wM*92Z5C6z<)-E}bhAZ;=VU##Rei|nx3DxV`b)a0qPlSc;j_@P;*R9QR3@!?yO?TY=PtS2Y0M6Og)l8A>xq{Z3)9Tc-^z-Pp?!^R2FKSAvdHtV(8N(+M?Y<$OVVX~Tf(W1-h;O=V-o@`s#Bde#42_`a|-9DSo<wDb3u3lOB*+VE|>TdX5mL5;S0>1v+5KsGvRcWmQ!#34$oe0I*WbzrP=_J?H=E-Sm8Sl;Zmklw@sUL0Y5R*rTHo+uAH0P3}2mH$roAIb&4?qp2RcDzQaX|@jLxZ&!t*dj7``zewT@UE?oXdRVto3ggeZzi+zaAZdhkp<^J+@R75K`z!+B5k|Xiga19mVI-PnUz7;n~d33ukBEF!osl;gC06BURR}gV66&dser)7pqjK!)%_6L50ZZ*;nt3D^&MwIU1+p%7^TIm4aLRXt@rmGGM2l$+3YO9<_!_Dy{>?WgFcknT~_pw<Tg57sFSVibGOvwvF2l4PWM4I$mS2SMHi!H2=Su9T#4jQ?>f;!n?iMEOBL`HN|>**QMgJjmR3o<G<(6D|8VfQ$~Q2Y#97EibUk;ik!G+v|qd=4Ye7f8%0e`+5hgG^+_oh%=~tt_7b#RQCSE%m~eFm5oNL~4+QS8sp_cno)901d0okKi3lFA9j{+I!$Xa#5^=M9h2}*YUIb(s1ib!|6+-46v0c;Z<$36YMVcmyJ?6<YNGwDFh4-FwQNK591)=U<`_bK**mW$`n=<%j7c1OwKs_k9-<of(PszIB8X;Gli=;8W^L=9CF?X545ERi?$Z9{)C`4ixpPL?86M}S)&};T>EikfUyyl*)byn?T53B!}ck1>KR^@lTpbVP?)JRn9ROR2*)VFD>K5S@`r|loObfRPGLJV!RgHIn)_A84j*mgp=G3FDxG}f3L^%_{nN|k_g$?4jV@KqoX|@CAFq(Bj}-n5HLY7;"""
raw=zlib.decompress(base64.b85decode(s))
assert hashlib.sha256(raw).hexdigest()=="93940aa29bbbe13d44398aa290246baa62561e58741a2319cf9bf41812b65836"
it=iter(raw)
def get():
    x=k=0
    while True:
        t=next(it);x|=(t&127)<<k
        if t<128:return x
        k+=7
def seq():return list(accumulate(get() for _ in range(get())))
red,blue=([seq() for _ in range(get())] for _ in range(2))
jobs=[(i,j) for i in range(len(red)) for j in seq()]
assert len(jobs)==597 and not list(it)

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using V=vector<int>;using U=uint64_t;using W=array<U,13>;using Clock=chrono::steady_clock;
int pc(int m){return __builtin_popcount(m);}int lo(int m){return __builtin_ctz(m);}
V bits(int m){V r;for(;m;m&=m-1)r.push_back(lo(m));return r;}
int perm(int m,const V&p){int r=0;for(;m;m&=m-1)r|=1<<p[lo(m)];return r;}
struct Sym{V pt,fl;};
struct Sys{
 int n;V F,P,cap;vector<Sym> sy;
 Sys(int n,V e):n(n){
  V L=e;
  for(int i=0;i<=n;i++)for(int j=0;j<i;j++){
   int u=(1<<i)|(1<<j);bool found=false;for(int m:e)if((m&u)==u)found=true;
   if(!found)L.push_back(u);
  }
  for(int m:L)if(m>>n)P.push_back(m^(1<<n));else F.push_back(m);
  sort(F.begin(),F.end());sort(P.begin(),P.end());
  vector<V> sig(n);for(int i=0;i<n;i++){
   int d=0;for(int m:F)if(m>>i&1){d++;sig[i].push_back(pc(m));}
   sort(sig[i].begin(),sig[i].end());
   for(int m:P)if(m>>i&1)sig[i].push_back(-pc(m));
   cap.push_back(17-n-d);
  }
  V p(n),used(n);
  auto rec=[&](auto&&self,int i)->void{
   if(i==n){
    for(int m:P)if(!binary_search(P.begin(),P.end(),perm(m,p)))return;
    V g;for(int m:F){
     int u=perm(m,p),j=lower_bound(F.begin(),F.end(),u)-F.begin();
     if(j==(int)F.size()||F[j]!=u)return;g.push_back(j);
    }sy.push_back({p,g});return;
   }
   for(int j=0;j<n;j++)if(!used[j]&&sig[i]==sig[j]){
    used[j]=1;p[i]=j;self(self,i+1);used[j]=0;
   }
  };rec(rec,0);
 }
};
int ix[18][18][18],full=(1<<18)-1;
map<int,vector<W>> eqcache;
const vector<W>& equations(int m){
 auto it=eqcache.find(m);if(it!=eqcache.end())return it->second;
 vector<W> eq;V a=bits(m),z=bits(full^m);
 if(a.size()>=3)for(int j=1;j<(int)a.size();j++)for(int i=0;i<j;i++)if(i||j>1)
  for(int k=1;k<(int)z.size();k++){
   W w{};for(int x:{z[0],z[k]})for(auto[h,t]:{make_pair(a[0],a[1]),make_pair(a[i],a[j])}){
    w[0]^=(h>x)^(t>x);array<int,3> q{h,t,x};sort(q.begin(),q.end());
    int v=ix[q[0]][q[1]][q[2]];w[v>>6]^=U(1)<<(v&63);
   }eq.push_back(w);
  }
 return eqcache.emplace(m,move(eq)).first->second;
}
struct Lin{
 W base[817]{};V piv;
 bool add(int m){
  for(const W&eq:equations(m)){
   W w=eq;bool put=false;
   for(int j=12;j>=0&&!put;j--)while(w[j]){
    int h=64*j+63-__builtin_clzll(w[j]);if(!h)return false;
    if(!base[h][j]){base[h]=w;piv.push_back(h);put=true;break;}
    for(int k=0;k<=j;k++)w[k]^=base[h][k];
   }
  }return true;
 }
 void undo(int size){while((int)piv.size()>size){int h=piv.back();piv.pop_back();base[h][h>>6]=0;}}
};
struct Row{int side,i,ch;V flat,col;};
struct Node{int u,d,l,r,c,id;};
struct DL{
 vector<Node>a;V size;
 DL(int primary,int all):size(all+1){
  for(int i=0;i<=all;i++)a.push_back({i,i,i<=primary?(i?i-1:primary):i,i<primary?i+1:(i==primary?0:i),i,-1});
 }
 void row(int id,const V&cs){
  int first=a.size(),last=first+cs.size()-1;
  for(int c:cs){int h=a.size(),u=a[c].u;
   a.push_back({u,c,h==first?last:h-1,h==last?first:h+1,c,id});a[c].u=a[u].d=h;size[c]++;
  }
 }
 void cover(int c){
  a[a[c].l].r=a[c].r;a[a[c].r].l=a[c].l;
  for(int h=a[c].d;h!=c;h=a[h].d)for(int j=a[h].r;j!=h;j=a[j].r){
   a[a[j].d].u=a[j].u;a[a[j].u].d=a[j].d;size[a[j].c]--;
  }
 }
 void uncover(int c){
  for(int h=a[c].u;h!=c;h=a[h].u)for(int j=a[h].l;j!=h;j=a[j].l){
   a[a[j].d].u=a[a[j].u].d=j;size[a[j].c]++;
  }
  a[a[c].l].r=a[a[c].r].l=c;
 }
};
struct Stop{};
struct Search{
 const Sys*x[2];int fp[2],prim;DL d;Lin lin;vector<Row> rows;V flats;
 long long nodes=0,cuts=0,pass=0,nodebound;Clock::time_point end;
 Search(const Sys&r,const Sys&b,long long lim,Clock::time_point t):x{&r,&b},fp{18,18+(int)r.F.size()},prim(17+r.F.size()+b.F.size()),d(prim,prim+72),nodebound(lim),end(t){
  for(int k:{0,1}){
   auto& own=*x[k];auto& oth=*x[1-k];
   for(int m:own.P)flats.push_back((m<<(k?8:0))|(1<<17));
   for(int i=0;i<own.n;i++){
    auto rec=[&](auto&&self,int j,int used,int ch)->void{
     if(j==(int)oth.F.size()){
      if(!ch)return;
      Row row{k,i,ch,{},{1+i+(k?8:0)}};
      for(int f:bits(ch)){
       row.col.push_back(fp[1-k]+f);
       row.flat.push_back(k?oth.F[f]|(1<<(8+i)):(oth.F[f]<<8)|(1<<i));
      }
      for(int h:bits(used))row.col.push_back(prim+1+(k?9*h+i:9*i+h));
      d.row(rows.size(),row.col);rows.push_back(move(row));return;
     }
     self(self,j+1,used,ch);int u=oth.F[j];
     if(!(u&used)&&pc(u|used)<=own.cap[i])self(self,j+1,u|used,ch|(1<<j));
    };rec(rec,0,0,0);
   }
  }
  for(int m:flats)assert(lin.add(m));
 }
 using GS=array<V,2>;
 void dfs(const GS&gs){
  if(++nodes>nodebound||((nodes&511)==0&&Clock::now()>end))throw Stop{};
  auto&a=d.a;int c=a[0].r;
  if(!c){
   pass++;if(pass<=1){cout<<" P";for(int m:flats)cout<<" "<<m;cout<<endl;}return;
  }
  for(int j=c;j;j=a[j].r)if(d.size[j]<d.size[c])c=j;
  if(!d.size[c])return;
  int cs=(c<=17)?(c>8):(c>=fp[1]);bool wire=c<=17;
  int elt=wire?c-1-(cs?8:0):c-fp[cs];
  GS st=gs;
  if(gs[cs].size()>1){
   st[cs].clear();for(int h:gs[cs]){
    auto&g=x[cs]->sy[h];if((wire?g.pt:g.fl)[elt]==elt)st[cs].push_back(h);
   }
  }
  d.cover(c);
  for(int h=a[c].d;h!=c;h=a[h].d){
   auto& row=rows[a[h].id];int k=row.side,u=row.i,ch=row.ch;
   // Under the column stabilizer the two color actions are independent.
   // Keep the minimum owner and the minimum transported pencil subset.
   bool ok=true;GS ns;
   for(int g:st[k]){int i=x[k]->sy[g].pt[u];if(i<u){ok=false;break;}if(i==u)ns[k].push_back(g);}
   if(!ok)continue;
   for(int g:st[1-k]){int v=perm(ch,x[1-k]->sy[g].fl);if(v<ch){ok=false;break;}if(v==ch)ns[1-k].push_back(g);}
   if(!ok)continue;
   int t=lin.piv.size(),l=flats.size();
   for(int m:row.flat){flats.push_back(m);if(!lin.add(m)){ok=false;cuts++;break;}}
   if(ok){
    for(int j=a[h].r;j!=h;j=a[j].r)d.cover(a[j].c);
    dfs(ns);
    for(int j=a[h].l;j!=h;j=a[j].l)d.uncover(a[j].c);
   }
   lin.undo(t);flats.resize(l);
  }d.uncover(c);
 }
 bool run(){
  GS g;for(int k:{0,1}){g[k].resize(x[k]->sy.size());iota(g[k].begin(),g[k].end(),0);}
  try{dfs(g);return true;}catch(Stop&){return false;}
 }
};
int main(){
 int t=0;for(int i=0;i<18;i++)for(int j=i+1;j<18;j++)for(int k=j+1;k<18;k++)ix[i][j][k]=++t;
 vector<Sys> cats[2];
 for(int k:{0,1}){int n;cin>>n;for(int i=0;i<n;i++){int l;cin>>l;V e(l);for(int&m:e)cin>>m;cats[k].emplace_back(8+k,e);}}
 vector<pair<int,int>> jobs;int a,b;while(cin>>a>>b)jobs.emplace_back(a,b);
 int cnt=0,done=0;long long ns=0,ct=0,p=0;V hard,found;
 auto end=Clock::now()+chrono::seconds(247);
 for(int j=0;j<(int)jobs.size();j++){
  if(Clock::now()>=end)break;auto[i,k]=jobs[j];
  Search s(cats[0][i],cats[1][k],7500,end);bool ok=s.run();
  cnt++;ns+=s.nodes;ct+=s.cuts;p+=s.pass;if(ok)done++;else hard.push_back(j);
  if(s.pass){found.push_back(j);cout<<"survivor job "<<j<<" "<<i<<" "<<k<<" count "<<s.pass<<" completed "<<ok<<endl;}
  if(cnt%50==0)cout<<"processed "<<cnt<<" completed "<<done<<" parity leaves "<<p<<endl;
 }
 cout<<"attempted "<<cnt<<" finished "<<done<<" nodes "<<ns<<" parity-pruned choices "<<ct<<" parity leaves "<<p<<endl;
 cout<<"unfinished attempted ids:";for(int j:hard)cout<<" "<<j;cout<<endl;
 cout<<"positive ids:";for(int j:found)cout<<" "<<j;cout<<endl;
}
'''
inp=[]
for cat in (red,blue):
    inp.append(str(len(cat)))
    inp.extend(" ".join(map(str,[len(e),*e])) for e in cat)
inp.extend(f"{i} {j}" for i,j in jobs)
with TemporaryDirectory() as d:
    p=Path(d);(p/"s.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17","s.cpp","-o","s"],cwd=p,check=True)
    subprocess.run(["./s"],cwd=p,input="\n".join(inp),text=True,check=True,timeout=266)
```
