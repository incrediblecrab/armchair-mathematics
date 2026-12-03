```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

# Eight odd faces, alpha(H)<=16, R<=1. Use the 24-triangle net from turn 13.
# Fix one net representative per face. For every SIX fixed representatives
# compute the full 72-by-72 relation on the remaining TWO: can five primal
# vertices merge these eight charges into even groups? Then propagate these
# pair constraints on whole connected face domains, not individual positions.
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using B=__uint128_t; using U=uint64_t;
B bit(int i){return B(1)<<i;}
int low(B m){return U(m)?__builtin_ctzll(U(m)):64+__builtin_ctzll(U(m>>64));}
int pc(B m){return __builtin_popcountll(U(m))+__builtin_popcountll(U(m>>64));}
const B ALL=(B(1)<<72)-1;
int ch[25][9],net[24]={1,4,6,11,15,17,18,20,25,28,30,35,
                         39,41,42,44,49,52,54,59,63,65,66,68},ni[72];
int v(int r,int i){return 9*r+(i+90)%9;}
array<int,3> F[72]; U adj[38]; B inc[38],dual[72],netmask=0;
vector<array<int,24>> sym;
vector<array<B,72>> block;
vector<unsigned char> dead;
template<int K> int rankof(const array<int,K>& t){
 int r=0;for(int j=0;j<K;j++)r+=ch[t[j]][j+1];return r;
}
template<class Fn>void subsets(unsigned m,int k,int *t,int i,Fn &fn){
 if(!k){fn();return;}
 while(__builtin_popcount(m)>=k){t[i]=__builtin_ctz(m);m&=m-1;subsets(m,k-1,t,i+1,fn);}
}
B component(B rem,int root){
 B w=bit(root)&rem,c=w;
 while(w){
    rem^=w;B n=0;for(B y=w;y;y&=y-1)n|=dual[low(y)];
    w=n&rem;c|=w;
 }
 return c;
}
void setup(){
 for(int n=0;n<=24;n++){ch[n][0]=1;for(int j=1;j<=n&&j<=8;j++)
    ch[n][j]=ch[n-1][j-1]+ch[n-1][j];}
 fill(ni,ni+72,-1);for(int j=0;j<24;j++){ni[net[j]]=j;netmask|=bit(net[j]);}
 int z=0;
 for(int i=0;i<9;i++)for(int s=0;s<2;s++){
    int u=v(0,i),w=v(0,i+1),m=v(1,i),p=v(2+s,i),q=v(2+s,i+1);
    for(array<int,3> f:{array<int,3>{u,m,p},{w,q,m},{36+s,p,q},{m,q,p}}){
       sort(f.begin(),f.end());F[z]=f;for(int x:f){
           inc[x]|=bit(z);for(int y:f)if(x!=y)adj[x]|=U(1)<<y;
       }z++;
    }
 }
 for(int i=0;i<72;i++)for(int j=0;j<72;j++){
   int c=0;for(int x:F[i])for(int y:F[j])c+=x==y;if(c==2)dual[i]|=bit(j);
 }
 for(int i=0;i<72;i++)if(ni[i]<0)assert(pc(component(ALL^netmask,i))<5);
 for(int h=0;h<9;h++)for(int d:{1,-1})for(int s=0;s<2;s++){
    array<int,24> im;bool ok=true;
    for(int j=0;j<24;j++){
       auto t=F[net[j]];for(int &x:t){
         if(x>=36)x=36+((x-36)^s);
         else{int r=x/9,k=x%9;x=v(r>=2?r^s:r,h+d*k-(r==1&&d<0));}
       }
       sort(t.begin(),t.end());int i=find(F,F+72,t)-F;assert(i<72);
       im[j]=ni[i];ok&=im[j]>=0;
    }
    if(ok)sym.push_back(im);
 }
 block.resize(ch[24][6]);dead.resize(ch[24][8]);
 // With six representatives covered, the two additional charges either
 // enter the same even component or enter the two currently odd components.
 for(int a=0;a<38;a++)for(int b=0;b<a;b++)for(int c=0;c<b;c++)
 for(int d=0;d<c;d++)for(int e=0;e<d;e++){
    U z=(U(1)<<a)|(U(1)<<b)|(U(1)<<c)|(U(1)<<d)|(U(1)<<e);
    B cover=0,g[5];unsigned ng[5]={},ncover=0;int q=0;
    while(z){
       U w=z&-z;B m=0;z^=w;
       while(w){U n=0;for(U y=w;y;y&=y-1){int u=__builtin_ctzll(y);m|=inc[u];n|=adj[u];}
         w=n&z;z^=w;}
       assert(!(cover&m));cover|=m;g[q]=m;
       for(B t=m&netmask;t;t&=t-1)ng[q]|=1u<<ni[low(t)];
       ncover|=ng[q++];
    }
    if(__builtin_popcount(ncover)<6)continue;
    array<int,6> t;
    auto visit=[&](){
       unsigned used=0;for(int j:t)used|=1u<<j;
       int odd[5],k=0;for(int h=0;h<q;h++)if(__builtin_parity(used&ng[h]))odd[k++]=h;
       if(k>2)return;
       auto &row=block[rankof<6>(t)];
       if(k==2){
          B x=g[odd[0]],y=g[odd[1]];
          for(B m=x;m;m&=m-1)row[low(m)]|=y;
          for(B m=y;m;m&=m-1)row[low(m)]|=x;
       }else for(int h=0;h<q;h++)for(B m=g[h];m;m&=m-1)row[low(m)]|=g[h];
    };
    subsets(ncover,6,t.data(),0,visit);
 }
 printf("six-net contexts %zu, net stabilizer %zu\n",block.size(),sym.size());fflush(stdout);
}
int classify(const array<int,8>& t,int only7,bool useDead){
 int r[8],ix[8][8];B root=0,D[8];
 for(int i=0;i<8;i++){r[i]=net[t[i]];root|=bit(r[i]);}
 for(int i=0;i<8;i++)for(int j=0;j<i;j++){
    array<int,6> a;int k=0;
    for(int h=0;h<8;h++)if(i!=h&&j!=h)a[k++]=t[h];
    ix[i][j]=ix[j][i]=rankof<6>(a);
 }
 if(block[ix[0][1]][r[0]]&bit(r[1]))return 1;
 int minsz[8];fill(minsz,minsz+8,only7?7:5);
 for(int i=0;i<8;i++){
   B m=ALL^(root^bit(r[i]));
   for(int j=0;j<8;j++)if(i!=j)m&=~block[ix[i][j]][r[j]];
   if(useDead){
      for(B z=m&netmask;z;z&=z-1){int x=low(z);
         auto a=t;a[i]=ni[x];sort(a.begin(),a.end());
         if(dead[rankof<8>(a)])m^=bit(x);
      }
   }
   D[i]=component(m,r[i]);
   if(pc(D[i])<minsz[i])return 2;
 }
 for(;;){
   bool change=false;int small=0;B uni=0;
   for(B m:D){small+=pc(m)<7;uni|=m;}
   if(small>2||pc(uni)<(only7?56:52))return 3;
   // If both exceptional faces are forced, they must touch opposite sides
   // of the single stretched seed edge, hence are adjacent in the host dual.
   if(small==2){
     int x=-1,y=-1;for(int i=0;i<8;i++)if(pc(D[i])<7){y=x;x=i;}
     B n=0;for(B z=D[x];z;z&=z-1)n|=dual[low(z)];
     if(!(n&D[y]))return 3;
     for(int i=0;i<8;i++)if(i!=x&&i!=y&&minsz[i]!=7){minsz[i]=7;change=true;}
   }
   for(int i=0;i<8;i++){
      B good=0;
      for(B z=D[i];z;z&=z-1){
         int x=low(z),forced=pc(D[i])<7;bool ok=true;
         B total=D[i];
         for(int j=0;j<8&&ok;j++)if(j!=i){
           B avail=D[j]&~(block[ix[i][j]][x]|bit(x));
           B c=(avail==D[j]?D[j]:component(avail,r[j]));
           int n=pc(c);forced+=n<7;
           ok=n>=minsz[j]&&forced<=2;total|=c;
         }
         if(ok&&pc(total)>=(only7?56:52))good|=bit(x);
      }
      if(good!=D[i]){
         D[i]=component(good,r[i]);change=true;
         if(pc(D[i])<minsz[i])return 4;
      }
   }
   if(!change)break;
 }
 return 0;
}
int main(){
 setup();array<int,8> t;
 vector<array<int,8>> reps;
 auto make=[&](){
    int r=rankof<8>(t);
    for(const auto &p:sym){
       auto a=t;for(int &i:a)i=p[i];sort(a.begin(),a.end());
       if(rankof<8>(a)<r)return;
    }
    reps.push_back(t);
 };
 subsets((1u<<24)-1,8,t.data(),0,make);
 printf("net octet orbits %zu\n",reps.size());fflush(stdout);
 // Exclusions for size>=5 transfer to the no-small case, not conversely.
 for(int only7=0;only7<=1;only7++){
   for(int pass=0;pass<8;pass++){
      long long h[5]={};auto next=dead;
      for(auto a:reps){
         if(dead[rankof<8>(a)])continue;
         int k=classify(a,only7,pass>0||only7);
         vector<int> im;
         for(const auto &p:sym){auto b=a;for(int &i:b)i=p[i];sort(b.begin(),b.end());
            im.push_back(rankof<8>(b));}
         sort(im.begin(),im.end());im.erase(unique(im.begin(),im.end()),im.end());
         h[k]+=im.size();
         if(k)for(int r:im)next[r]=1;
      }
      printf("only7 %d pass %d remaining %lld; new cover/single/size/pair exclusions %lld %lld %lld %lld\n",
             only7,pass+1,h[0],h[1],h[2],h[3],h[4]);fflush(stdout);
      if(next==dead)break;dead.swap(next);if(!h[0])break;
   }
 }
}
'''
with TemporaryDirectory() as tmp:
    p=Path(tmp)
    (p/"pairs.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or shutil.which("clang++"),"-O3","-std=c++17",
                    str(p/"pairs.cpp"),"-o",str(p/"pairs")],check=True)
    try:
        subprocess.run([str(p/"pairs")],check=True,timeout=277)
    except subprocess.TimeoutExpired:
        print("Time limit; only completed passes above give counts.",flush=True)
```
