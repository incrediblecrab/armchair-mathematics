```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# The j=1 cuts can be imposed before choosing any (3,3) centers or
# pairing any rows. If s_a denotes singleton hits in layer a and F_e
# the (4,2) triple hits through e, the condition is
#   2 F_e - sum_{a containing e} s_a == 0 mod 3.
# Once every four-cycle is covered, this reduces to
#   (# selected five-cycles with adjacent pair e)
#   + (# selected (4,2) with outer edge e) == 1 mod 3.
# The program checks the reduction from actual products as well.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <random>
#include <set>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using P=uint64_t;
const P I=0xfedcba9876543210ULL;
int img(P p,int i){return (p>>(4*i))&15;}
P sw(P p,int i,int j){P d=img(p,i)^img(p,j);return p^(d<<(4*i))^(d<<(4*j));}
P mul(P p,P q){P z=0;for(int i=0;i<16;i++)z|=P(img(q,img(p,i)))<<(4*i);return z;}
P inv(P p){P z=0;for(int i=0;i<16;i++)z|=P(i)<<(4*img(p,i));return z;}
P cyc(vector<int> a){P p=I;for(int i=0;i<(int)a.size();i++)p^=P(a[i]^a[(i+1)%a.size()])<<(4*a[i]);return p;}
struct Dec {int n=0,key=0; array<int,8> len{},fst{};};
Dec dec(P x){
    Dec d;int mask=65535;
    while(mask){int i=__builtin_ctz(mask),j=i,l=0;
        do {mask^=1<<j;j=img(x,j);l++;} while(j!=i);
        if(l>1){d.fst[d.n]=i;d.len[d.n++]=l;}
    }
    // A code of 2^length counts would alias (3,3) and (4).
    // Only the following types enter the shell.
    int n2=0,n3=0,n4=0,n5=0;
    for(int k=0;k<d.n;k++){int l=d.len[k];n2+=l==2;n3+=l==3;n4+=l==4;n5+=l==5;}
    if(d.n==1&&n4)d.key=4;
    if(d.n==1&&n5)d.key=5;
    if(d.n==2&&n4&&n2)d.key=42;
    if(d.n==2&&n3&&n2)d.key=32;
    if(d.n==2&&n3==2)d.key=33;
    if(d.n==3&&n2==3)d.key=222;
    if(d.n==3&&n2==2&&n3)d.key=322;
    if(d.n==4&&n2==4)d.key=2222;
    return d;
}
int eid[16][16];vector<pair<int,int>> E;
struct Row {P p;int r,mask;};
struct Hash{size_t operator()(P z)const{z^=z>>30;z*=0xbf58476d1ce4e5b9ULL;z^=z>>27;return z*0x94d049bb133111ebULL^(z>>31);}};
struct Run{
 mt19937 gen;P q,qi;vector<Row> rows;
 unordered_map<P,P,Hash> owner;unordered_set<P,Hash>C,frozen;
 Run(int b,P p):gen(16700+b),q(p),qi(inv(p)){owner.reserve(2300000);C.reserve(25000);}
 P rel(P x,int r){return r?mul(x,qi):x;}
 P act(P x,int r){return r?mul(x,q):x;}
 bool legal(P x,P ignore=0){
    if(C.count(x))return false;
    for(auto [i,j]:E){auto it=owner.find(sw(x,i,j));if(it!=owner.end()&&it->second!=ignore)return false;}return true;
 }
 void add(P x){assert(C.insert(x).second);for(auto [i,j]:E)assert(owner.emplace(sw(x,i,j),x).second);}
 void del(P x){assert(C.erase(x));for(auto [i,j]:E)assert(owner.erase(sw(x,i,j)));}
 void generate(){
   for(int r=0;r<2;r++)for(int a=0;a<16;a++)for(int b=a+1;b<16;b++)
   for(int c=b+1;c<16;c++)for(int d=c+1;d<16;d++){
      array<int,3> t={b,c,d};do{P s=cyc({a,t[0],t[1],t[2]});
      rows.push_back({act(s,r),r,(1<<a)|(1<<b)|(1<<c)|(1<<d)});}while(next_permutation(t.begin(),t.end()));
   }
   shuffle(rows.begin(),rows.end(),gen);
 }
 bool four(){
   generate();add(I);add(q);frozen={I,q};
   int fives[2]={}, nfrozen=0;
   for(P x:C)for(int r=0;r<2;r++)fives[r]+=dec(rel(x,r)).key==5;
   vector<int> L(16);iota(L.begin(),L.end(),0);
   for(int z=0;z<500000&&(fives[0]<910||fives[1]<910);z++){
      int r=fives[0]==910?1:fives[1]==910?0:z%2;
      shuffle(L.begin(),L.end(),gen);P x=act(cyc({L[0],L[1],L[2],L[3],L[4]}),r);
      int other=(dec(rel(x,1-r)).key==5);
      if(fives[1-r]+other>910||!legal(x))continue;
      add(x);frozen.insert(x);fives[r]++;fives[1-r]+=other;nfrozen++;
   }
   printf("five-cycle seed counts %d %d; new centers %d\n",fives[0],fives[1],nfrozen);
   vector<int> ord(120);iota(ord.begin(),ord.end(),0);
   for(int round=0;round<75;round++){
      int miss=0,stuck=0,evict=0;
      for(auto s:rows){
         if(owner.count(s.p))continue;
         miss++; shuffle(ord.begin(),ord.end(),gen);
         P best=0;vector<P> badbest;int cost=100;
         for(int k:ord){auto [i,j]=E[k];if(s.mask&((1<<i)|(1<<j)))continue;
            P x=sw(s.p,i,j);
            if(dec(rel(x,1-s.r)).key==5)continue;
            vector<P> bad;
            bool impossible=false;
            for(auto [u,v]:E){auto it=owner.find(sw(x,u,v));if(it==owner.end())continue;
               P y=it->second;if(frozen.count(y)){impossible=true;break;}
               if(find(bad.begin(),bad.end(),y)==bad.end())bad.push_back(y);
               if((int)bad.size()>=cost||bad.size()>2){impossible=true;break;}
            }
            if(impossible)continue;best=x;badbest=bad;cost=bad.size();if(!cost)break;
         }
         if(!best){stuck++;continue;}
         for(P y:badbest){del(y);evict++;}add(best);
      }
      if(round<3||!miss||round==74)printf("four-pass %d missing at visit %d evictions %d stuck %d\n",round,miss,evict,stuck);
      if(!miss)return true;
      if(stuck==miss)return false;
      shuffle(rows.begin(),rows.end(),gen);
   }
   return all_of(rows.begin(),rows.end(),[&](Row s){return owner.count(s.p);});
 }
 int outer(P x,Dec d){
   for(int k=0;k<d.n;k++)if(d.len[k]==2){int i=d.fst[k];return eid[i][img(x,i)];}return -1;
 }
 vector<int> loads(int r){
   vector<int> h(120);
   for(P x:C){P z=rel(x,r);auto d=dec(z);
      if(d.key==42)h[outer(z,d)]++;
      if(d.key==5)for(int i=0;i<16;i++)if(i!=img(z,i))h[eid[i][img(z,i)]]++;
   }return h;
 }
 bool tune(int r){
    auto h=loads(r);auto bad=[&](){return count_if(h.begin(),h.end(),[](int n){return n%3!=1;});};
    printf("root %d initial bad single-edge cuts %td\n",r,bad());
    for(int pass=0;pass<20&&bad();pass++){
       vector<P> cols(C.begin(),C.end());sort(cols.begin(),cols.end());shuffle(cols.begin(),cols.end(),gen);
       vector<int> ord(120);iota(ord.begin(),ord.end(),0);
       for(P x:cols){
          if(!C.count(x)||frozen.count(x))continue;
          P z=rel(x,r);auto d=dec(z);if(d.key!=42)continue;
          int t=dec(rel(x,1-r)).key;if(t==5||t==42)continue;
          int e=outer(z,d),old=h[e]%3;if(old==1)continue;
          auto [i,j]=E[e];P row=sw(x,i,j), rz=sw(z,i,j);
          shuffle(ord.begin(),ord.end(),gen);
          for(int f:ord){
            auto [u,v]=E[f];if(f==e||img(rz,u)!=u||img(rz,v)!=v||h[f]%3==1)continue;
            if(old!=2&&h[f]%3!=0)continue;
            P y=sw(row,u,v);int ty=dec(rel(y,1-r)).key;if(ty==5||ty==42)continue;
            if(!legal(y,x))continue;
            del(x);add(y);h[e]--;h[f]++;break;
          }
       }
    }
    assert(h==loads(r));printf("root %d final bad single-edge cuts %td\n",r,bad());return !bad();
 }
 void verify(int r){
    vector<int> h=loads(r),hf(120),byedge(120);unordered_map<P,int,Hash> single;
    int x5=0,x42=0,x33=0,d322=0,m4=0,faces=0;
    set<P> fourhits;
    for(P x:C){
       P z=rel(x,r);auto dz=dec(z);int k=dz.key;
       x5+=k==5;x42+=k==42;x33+=k==33;d322+=k==322;m4+=k==2222;
       if(k!=5&&k!=42&&k!=33)continue;
       for(auto [i,j]:E){
          P s=sw(z,i,j);auto d=dec(s);
          if(d.key==4)assert(fourhits.insert(s).second);
          if(d.key==32){P a=0;for(int b=0;b<d.n;b++)if(d.len[b]==2){int u=d.fst[b];a=sw(s,u,img(s,u));}
             assert(a);single[a]++;
          }
          if(d.key==222){faces++;for(int b=0;b<3;b++){int u=d.fst[b];hf[eid[u][img(s,u)]]++;}}
       }
    }
    int ns=0,odd=0;
    for(auto [a,n]:single){ns+=n;odd+=n%2;assert(n<=78);
       for(auto [i,j]:E)if(img(a,i)!=i&&img(a,j)!=j)byedge[eid[i][j]]+=n;}
    int bad=0;for(int i=0;i<120;i++){
       int actual=(2*hf[i]-byedge[i]+300000)%3;
       int reduced=(182+h[i])%3;
       assert(actual==reduced);bad+=actual!=0;
    }
    assert(fourhits.size()==10920&&5*x5+x42==10920&&faces==2*x42);
    // Numerator of the number of four-edge matching centers, denominator 8.
    int num=2*(120120-faces)-3*(87360-ns);
    printf("root %d (5,42,33,322,2222) %d %d %d %d %d, singletons %d, odd layers %d, required four-matchings %d/8; actual j1 violations %d\n",r,x5,x42,x33,d322,m4,ns,odd,num,bad);
 }
 void run(){
    if(!four()){printf("four-cover incomplete, NOT an exclusion\n");return;}
    bool a=tune(0),b=tune(1);
    verify(0);verify(1);
    assert(owner.size()==120*C.size());
    printf("simultaneously tuned %d, selected %zu, distinct te %zu\n",a&&b,C.size(),owner.size());
 }
};
int main(){
 setbuf(stdout,nullptr);for(int i=0;i<16;i++)for(int j=i+1;j<16;j++){eid[i][j]=eid[j][i]=E.size();E.push_back({i,j});}
 for(int b=0;b<2;b++){printf("BRANCH %d\n",b);P q=b?sw(cyc({0,1,2,3}),4,5):cyc({0,1,2,3,4});Run u(b,q);u.run();}
}
'''
with TemporaryDirectory() as d:
    p=Path(d)/"cuts.cpp"
    p.write_text(src)
    exe=str(p.with_suffix(""))
    subprocess.run(["g++","-O3","-std=c++17",str(p),"-o",exe],check=True)
    subprocess.run([exe],check=True,timeout=277)
```
