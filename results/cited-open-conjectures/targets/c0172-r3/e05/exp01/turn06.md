```python
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

spec=[(61,2),(765,4),(1005,1),(15101,2),(26605,4),(68470315245,1),(45,1)]
def canon(p):
    d={}
    return tuple(d.setdefault(c,len(d)) for c in p)
pat=sorted(set(map(canon,product(range(4),repeat=4))))
lines=[]
t=0
for g,k in spec:
    n=next(n for n in range(4,12) if g<1<<(n*(n-1)//2))
    for s in range(k):
        order=[(s+j)%4 for j in range(4)]+list(range(4,n))
        adj=[[j for j in range(n) if j!=i and g>>(max(order[i],order[j])*(max(order[i],order[j])-1)//2+min(order[i],order[j]))&1] for i in range(n)]
        tab={}
        for p in pat:
            rs=set()
            for z in product(range(4),repeat=n-4):
                a=p+z
                m=[sum(1<<c for c in {a[j] for j in N}) for N in adj]
                if all(v.bit_count()>=3 for v in m[4:]):
                    rs.add(tuple(15 if v.bit_count()>=3 else v for v in m[:4]))
            tab[p]=rs
        for p in product(range(4),repeat=4):
            inv=list(dict.fromkeys(p));inv+=sorted(set(range(4))-set(inv))
            image=[sum(1<<inv[c] for c in range(4) if m>>c&1) for m in range(16)]
            for r in tab[canon(p)]:
                lines.append(" ".join(map(str,(sum(c*4**(3-j) for j,c in enumerate(p)),t,*(image[v] for v in r)))))
        t+=1

src=r'''
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
struct R{int h,m,u,k;};
vector<R> tab[256][15];
int pc(int x){return __builtin_popcount(x);}
int idx(int h,int m,int u,int k){return ((h*4+m)*4+u)*4+k;}
int edge(int i,int j){if(i>j)swap(i,j);return 4+j*(j-1)/2+i;}
int canon(int x,int n){
 int cm[4]={-1,-1,-1,-1},next=0,y=0;
 for(int j=0;j<n;j++){int c=x>>(2*j)&3;if(cm[c]<0)cm[c]=next++;y|=cm[c]<<(2*j);}
 return y;
}
using Bits=vector<U>;
bool sub(const Bits&a,const Bits&b){for(int i=0;i<(int)a.size();i++)if(a[i]&~b[i])return false;return true;}
struct Site{
 vector<int> words,reps;
 vector<Bits> rows,global;
 int vars[7],role,site;
 void setup(int i,bool hole){
  site=i;int u[3],m[3],own=(i+1)%4;u[0]=own;u[1]=(i+2)%4;u[2]=(i+3)%4;
  for(int j=0;j<3;j++){
   m[j]=edge(u[(j+2)%3],u[j]);vars[2*j]=m[j];vars[2*j+1]=u[j];
  }
  vars[6]=edge(i,own);
  // Each U goes to the patch missing its predecessor. Assign each M to
  // one of its two patches using a tournament on their missing vertices.
  role=0;
  for(int j=0;j<3;j++){
   int other=u[(j+1)%3];
   if((other-i+4)%4==1||((other-i+4)%4==2&&i<other))role|=1<<j;
  }
  for(int x=(hole?14:0);x<(hole?15:14);x++)for(int y=0;y<14;y++)for(int z=0;z<14;z++)
   words.push_back((x*14+y)*14+z);
  rows.resize(words.size());
  int col=0;
  for(int p=0;p<16384;p++)if(canon(p,7)==p){
   int a[7];for(int j=0;j<7;j++)a[j]=p>>(2*j)&3;
   if(col%64==0)for(auto&r:rows)r.push_back(0);
   U bit=1ULL<<(col%64);col++;
   for(int h=0;h<4;h++){
    int I[3];for(int j=0;j<3;j++)I[j]=idx(h,a[2*j],a[2*j+1],a[(2*j+2)%6]);
    for(int id=0;id<(int)words.size();id++){
     if(rows[id].back()&bit)continue;
     int w=words[id];
     for(auto x:tab[I[0]][w/196])if(pc(x.u|1<<a[6])>=3)
      for(auto y:tab[I[1]][w/14%14])if(!(role&2)||pc(y.m|x.k)>=3)
       for(auto z:tab[I[2]][w%14])if(pc(x.h|y.h|z.h)>=3&&(!(role&4)||pc(z.m|y.k)>=3)&&(!(role&1)||pc(x.m|z.k)>=3)){
        rows[id].back()|=bit;goto done;
       }
     done:;
    }
   }
  }
  for(int id=0;id<(int)words.size();id++){
   bool dom=false;for(int j:reps)if(sub(rows[j],rows[id])){dom=true;break;}
   if(dom)continue;
   reps.erase(remove_if(reps.begin(),reps.end(),[&](int j){return sub(rows[id],rows[j]);}),reps.end());
   reps.push_back(id);
  }
  vector<int> lookup(16384);int seq=0;
  for(int p=0;p<16384;p++)if(canon(p,7)==p)lookup[p]=seq++;
  assert(seq==col);global.resize(reps.size());
  col=0;int rainbow=0;
  for(int x=0;x<(1<<20);x++)if(canon(x,10)==x){
   int p=0;for(int k=0;k<7;k++)p|=(x>>(2*vars[k])&3)<<(2*k);
   int f=lookup[canon(p,7)];
   if(col%64==0)for(auto&r:global)r.push_back(0);
   for(int j=0;j<(int)reps.size();j++)if(rows[reps[j]][f>>6]>>(f&63)&1)
    global[j].back()|=1ULL<<(col%64);
   col++;if((x&255)==228)rainbow++;
  }
  int mn=col,mx=0;
  for(auto&r:global){int sz=0;for(U v:r)sz+=__builtin_popcountll(v);mn=min(mn,sz);mx=max(mx,sz);}
  cout<<"site "<<i<<" hole "<<hole<<" M role "<<role<<" local-min "<<reps.size()<<" global-patterns "<<col<<" min/max size "<<mn<<"/"<<mx<<endl;
 }
};
struct Pair{int a,b,sz;Bits bits;};
vector<Pair> pairs(Site&a,Site&b){
 vector<Pair> all;
 for(int j=0;j<(int)a.reps.size();j++)for(int k=0;k<(int)b.reps.size();k++){
  Bits bits=a.global[j];int sz=0;for(int v=0;v<(int)bits.size();v++){bits[v]&=b.global[k][v];sz+=__builtin_popcountll(bits[v]);}
  all.push_back({j,k,sz,move(bits)});
 }
 sort(all.begin(),all.end(),[](auto&a,auto&b){return a.sz<b.sz;});
 vector<Pair> out;
 for(auto &p:all){
  bool dom=false;for(auto&r:out)if(sub(r.bits,p.bits)){dom=true;break;}
  if(!dom)out.push_back(move(p));
 }
 cout<<"pair "<<a.site<<b.site<<" minima "<<out.size()<<"/"<<all.size()<<" smallest "<<out[0].sz<<endl;
 return out;
}
int main(){
 int i,t,a,b,c,d;while(cin>>i>>t>>a>>b>>c>>d)tab[i][t].push_back({a,b,c,d});
 Site S[4];
 for(int j=1;j<4;j++)S[j].setup(j,false);
 auto R=pairs(S[2],S[3]);
 for(bool hole:{true,false}){
  S[0]=Site();S[0].setup(0,hole);auto L=pairs(S[0],S[1]);
  uint64_t bad=0,good=0;
  for(auto&l:L)for(auto&r:R){
   bool ok=false;for(int k=0;k<(int)l.bits.size();k++)if(l.bits[k]&r.bits[k]){ok=true;break;}
   if(ok)good++;
   else{
    if(!bad)cout<<"first owned-rule failure words "<<S[0].words[S[0].reps[l.a]]<<" "<<S[1].words[S[1].reps[l.b]]<<" "<<S[2].words[S[2].reps[r.a]]<<" "<<S[3].words[S[3].reps[r.b]]<<endl;
    bad++;
   }
  }
  cout<<"hole "<<hole<<" compatible "<<good<<" rejected by owned rule "<<bad<<endl;
 }
}
'''
with TemporaryDirectory() as tmp:
    w=Path(tmp);(w/"cover.cpp").write_text(src)
    subprocess.run(["g++","-O3","-march=native","-std=c++17","cover.cpp","-o","cover"],cwd=w,check=True)
    subprocess.run(["./cover"],cwd=w,input="\n".join(lines),text=True,check=True)
```
