```python
from itertools import combinations as C, product
from functools import lru_cache
from collections import Counter
import subprocess, tempfile
from pathlib import Path

@lru_cache(None)
def poly(p):
    if len(p)<3: return ((),)
    return tuple(((p[0],p[k],p[-1]),)+u+v for k in range(1,len(p)-1)
                 for u in poly(p[:k+1]) for v in poly(p[k:]))
def disks(n):
    if not n:
        yield from poly(tuple(range(10)))
        return
    for k in range(3,11):
        for ns in C(range(10),k):
            arcs=[tuple(i%10 for i in range(a,b+1))
                  for a,b in zip(ns,ns[1:]+(ns[0]+10,))]
            for f in product(*(poly(a) for a in arcs)):
                yield tuple((10,a[0],a[-1]) for a in arcs)+sum(f,())
rows=[]
for n in (0,1):
    for f in disks(n):
        E={tuple(sorted(q)) for t in f for q in C(t,2)}
        helper=({(1,7),(2,7)}<=E or {(3,8),(3,9)}<=E)
        cross=any((a,b) in E for a in (1,2) for b in (8,9))
        if not(cross or (helper and not n)): continue
        def sch(s):
            return sum(1<<j for j,(a,b) in enumerate(q for q in C(range(5),2) if q[1]>q[0]+1)
                       if tuple(sorted((s[a],s[b]))) in E)
        L=sch((0,1,2,3,4)); R=sch((0,9,8,7,6))
        N=[sum(1<<b for b in range(11) if tuple(sorted((a,b))) in E) for a in range(11)]
        marks=[sum(1<<v for v in t) for t in f if not({1,2,8,9}&set(t))]
        rows.append((n,int(helper and not n),int(cross),L,R,*N,len(marks),*marks))

cpp=r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <vector>
#include <map>
#include <set>
#include <numeric>
using namespace std;
using U=unsigned long long;
int pc(int x){return __builtin_popcount(x);}
const int H=64; // 256 spoke/outer color templates, 16 demand delegations each
using B=array<U,H>;
int sz(const B&a){int n=0;for(auto u:a)n+=__builtin_popcountll(u);return n;}
bool sub(const B&a,const B&b){for(int i=0;i<H;i++)if(a[i]&~b[i])return false;return true;}
struct Rec{int n,h,c,l,r,id,m; B sig;};
vector<Rec>S;
int rot(int x){return x?x%3+1:0;}
void generate(){
 int n,h,c,l,r,N[11],m,F[8],id=0;
 int deleg[16][16]={};
 for(int a=0;a<16;a++)for(int b=0;b<16;b++)
   for(int t=0;t<16;t++)if((a&t)==t&&(b&(15^t))==(15^t))deleg[a][b]|=1<<t;
 while(scanf("%d%d%d%d%d",&n,&h,&c,&l,&r)==5){
   for(int &w:N)scanf("%d",&w);scanf("%d",&m);
   int p[32]={};for(int j=0;j<m;j++)scanf("%d",&F[j]);
   for(int t=1;t<(1<<m);t++)p[t]=p[t&(t-1)]|F[__builtin_ctz(t)];
   int s0=S.size();
   for(int t=0;t<(1<<m);t++)S.push_back({n,h,c,l,r,id,t,{}});
   for(int k=0;k<256;k++){
     int y=k&3,z=(k>>2)&3,b=(k>>4)&3,d=k>>6;
     int col[]={0,1,y,z,b,d,rot(b),rot(z),rot(y),rot(1),0};
     // All seam vertices of the glued graph have degree at least three.
     // Known global skeleton colors may come from the neighboring sector.
     int base[]={0,(1<<0)|(1<<y),(1<<1)|(1<<z),(1<<y)|(1<<b),
                     (1<<z)|(1<<d)|(1<<rot(rot(d)))};
     int V[]={0,1,2,3,4},W[]={0,9,8,7,6};
     for(int q=0;q<(n?4:1);q++){
       col[10]=q;
       auto cm=[&](int w){int a=0;while(w){int s=__builtin_ctz(w);a|=1<<col[s];w&=w-1;}return a;};
       int no=0;for(int j=0;j<m;j++)if(pc(cm(F[j]))!=3)no|=1<<j;
       int need=0;
       for(int a:{5,10})if(N[a]&&pc(cm(N[a]))<min(3,pc(N[a])))need|=1<<a;
       int A=0,Bb=0;
       for(int j=1;j<=4;j++){
         int rb=0;for(int s=0;s<4;s++)if((base[j]>>s)&1)rb|=1<<rot(s);
         if(pc(cm(N[V[j]])|base[j])>=3)A|=1<<(j-1);
         if(pc(cm(N[W[j]])|rb)>=3)Bb|=1<<(j-1);
       }
       for(int t=0;t<(1<<m);t++)if(!(t&no)&&!(need&~p[t])){
         int a=A,bb=Bb;
         for(int j=1;j<=4;j++){
           if(p[t]&(1<<V[j]))a|=1<<(j-1);
           if(p[t]&(1<<W[j]))bb|=1<<(j-1);
         }
         const int ds=deleg[a][bb];
         S[s0+t].sig[k>>2]|=(U)ds<<(16*(k%4));
       }
     }
   }
   id++;
 }
}
void census(int mode){
 map<B,int>M;int all=0,empty=0;int ex=-1;
 for(int i=0;i<(int)S.size();i++){auto&s=S[i];
   if(mode==0&&!s.h)continue;if(mode==1&&s.n)continue;
   all++;M.emplace(s.sig,i);
   if(sz(s.sig)==0){empty++;if(ex<0)ex=i;}
 }
 vector<int> v;
 for(auto&kv:M)if(sz(kv.first))v.push_back(kv.second);
 sort(v.begin(),v.end(),[](int a,int b){return sz(S[a].sig)<sz(S[b].sig);});
 vector<int> mins;
 for(int a:v){bool ok=true;for(int b:mins)if(sub(S[b].sig,S[a].sig)){ok=false;break;}if(ok)mins.push_back(a);}
 printf("mode %d: marked sectors %d distinct signatures %zu empty %d nonempty minima %zu",mode,all,M.size(),empty,mins.size());
 if(ex>=0)printf(" first empty core/mark %d/%d",S[ex].id,S[ex].m);puts("");fflush(stdout);
 long long bad2=0,bad3=0,tot3=0;int hard[3]={};B ab;
 if(mins.size()>1600){puts("triple scan skipped");return;}
 for(int j=0;j<(int)mins.size();j++)for(int i=0;i<=j;i++){
   for(int w=0;w<H;w++)ab[w]=S[mins[i]].sig[w]&S[mins[j]].sig[w];
   bool nul=!sz(ab);bad2+=nul;
   for(int k=j;k<(int)mins.size();k++){tot3++;bool pass=false;
     if(!nul)for(int w=0;w<H;w++)if(ab[w]&S[mins[k]].sig[w]){pass=true;break;}
     if(!pass){if(!bad3){hard[0]=mins[i];hard[1]=mins[j];hard[2]=mins[k];}bad3++;}
   }
 }
 printf("nonempty minima multiset triples %lld missed %lld; disjoint pairs %lld",tot3,bad3,bad2);
 if(bad3)for(int a:hard)printf(" %d/%d",S[a].id,S[a].m);puts("");fflush(stdout);
}
int main(){generate();for(int i=0;i<3;i++)census(i);}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/'test.cpp').write_text(cpp)
    subprocess.run(['g++','-std=c++17','-O3',str(p/'test.cpp'),'-o',str(p/'test')],check=True)
    subprocess.run([str(p/'test')],input=''.join(' '.join(map(str,row))+'\n' for row in rows),text=True,check=True)
```
