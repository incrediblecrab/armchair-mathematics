```python
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil, subprocess

# Resolve the marked-edge exception in the six-odd-face test for a=16.
# A region with fewer than seven host triangles must have exactly five:
# its perimeter is at most size+2, odd, and at least 7. Its boundary uses
# the sole stretch. Two such regions must contain opposite incident host
# triangles of that edge. Freeze one terminal per small region there, and
# prune the other terminals using their full seven-triangle mobility.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdint>
#include <set>
#include <vector>
using namespace std;
using B=__uint128_t; using U=uint64_t;
B bit(int i){return B(1)<<i;}
int low(B m){return U(m)?__builtin_ctzll(U(m)):64+__builtin_ctzll(U(m>>64));}
int pc(B m){return __builtin_popcountll(U(m))+__builtin_popcountll(U(m>>64));}
const B ALL=(B(1)<<72)-1;
int ch[73][7],ds[38][38],dd[72][72],P[36][72];
int rankn(const int *x,int n){int r=0;for(int i=0;i<n;i++)r+=ch[x[i]][i+1];return r;}
int rank4(int a,int b,int c,int d){return ch[a][1]+ch[b][2]+ch[c][3]+ch[d][4];}
array<int,3> face[72]; U adj[38]; B inc[38],dual[72];
vector<unsigned char> four;
vector<B> covers5;
int v(int r,int i){return 9*r+(i+90)%9;}
void setup(){
 for(int n=0;n<=72;n++){ch[n][0]=1;for(int k=1;k<=6&&k<=n;k++)
     ch[n][k]=ch[n-1][k-1]+ch[n-1][k];}
 int j=0;
 for(int i=0;i<9;i++)for(int s=0;s<2;s++){
    int u=v(0,i),w=v(0,i+1),m=v(1,i),p=v(2+s,i),q=v(2+s,i+1);
    for(array<int,3> f:{array<int,3>{u,m,p},{w,q,m},{36+s,p,q},{m,q,p}}){
       sort(f.begin(),f.end());face[j]=f;
       for(int x:f){inc[x]|=bit(j);for(int y:f)if(x!=y)adj[x]|=U(1)<<y;}j++;
    }
 }
 for(int i=0;i<72;i++)for(int j=0;j<72;j++){
    int n=0;for(int x:face[i])for(int y:face[j])n+=x==y;
    if(n==2)dual[i]|=bit(j);
 }
 for(int i=0;i<38;i++)for(int j=0;j<38;j++)ds[i][j]=i==j?0:((adj[i]>>j)&1?1:99);
 for(int k=0;k<38;k++)for(int i=0;i<38;i++)for(int j=0;j<38;j++)
    ds[i][j]=min(ds[i][j],ds[i][k]+ds[k][j]);
 for(int i=0;i<72;i++)for(int j=0;j<72;j++){
    int d=99;for(int x:face[i])for(int y:face[j])d=min(d,1+ds[x][y]);dd[i][j]=d;
 }
 int g=0;for(int h=0;h<9;h++)for(int d:{1,-1})for(int s=0;s<2;s++,g++){
    for(int i=0;i<72;i++){
       auto t=face[i];for(int &x:t){
         if(x>=36)x=36+((x-36)^s);
         else{int r=x/9,k=x%9;x=v(r>=2?r^s:r,h+d*k-(r==1&&d<0));}
       }
       sort(t.begin(),t.end());P[g][i]=find(face,face+72,t)-face;assert(P[g][i]<72);
    }
 }
 four.resize(ch[72][4]);
 for(int d=3;d<72;d++)for(int c=2;c<d;c++)for(int b=1;b<c;b++)for(int a=0;a<b;a++)
   four[rank4(a,b,c,d)]=min({dd[a][b]+dd[c][d],dd[a][c]+dd[b][d],dd[a][d]+dd[b][c]});
 set<U> layer;for(int u=0;u<38;u++)layer.insert(U(1)<<u);
 for(int k=1;k<=5;k++){
    set<U> next;
    for(U z:layer){
       B m=0;U n=0;
       for(U y=z;y;y&=y-1){int u=__builtin_ctzll(y);m|=inc[u];n|=adj[u];}
       if(k==5){covers5.push_back(m);continue;}
       for(U y=n&~z;y;y&=y-1)next.insert(z|(y&-y));
       for(B x=m;x;x&=x-1){int a=low(x);
        for(B y=x&(x-1);y;y&=y-1){int b=low(y);
         for(B w=y&(y-1);w;w&=w-1){int c=low(w);
          for(B h=w&(w-1);h;h&=h-1){
            auto &t=four[rank4(a,b,c,low(h))];t=min<int>(t,k);
          }
         }
        }
       }
    }
    layer.swap(next);
 }
 sort(covers5.begin(),covers5.end());covers5.erase(unique(covers5.begin(),covers5.end()),covers5.end());
}

template<class Fn> void subsets(B m,int k,int *s,int at,Fn &fn){
 if(!k){fn(s);return;}
 while(m){
   s[at]=low(m);m&=m-1;
   subsets(m,k-1,s,at+1,fn);
 }
}

B bigcomponents(B rem){
 B good=0;
 while(rem){
    B w=rem&-rem,p=w;rem^=w;
    while(w){
       B n=0;for(B y=w;y;y&=y-1)n|=dual[low(y)];
       w=n&rem;rem^=w;p|=w;
    }
    if(pc(p)>=7)good|=p;
 }
 return good;
}
int omit(const int *x,int n,int j){
 int r=0,k=1;for(int i=0;i<n;i++)if(i!=j)r+=ch[x[i]][k++];return r;
}

void run(int a,int b){
 int anchors=1+(b>=0),k=6-anchors,buf[6];
 B fixed=bit(a)|(b<0?B(0):bit(b)),free=ALL^fixed;
 vector<unsigned char> joined(ch[72][k],0);
 auto mark=[&](int *s){joined[rankn(s,k)]=1;};
 for(B m:covers5)if((m&fixed)==fixed)subsets(m^fixed,k,buf,0,mark);
 vector<B> cur(ch[72][k-1],0),next(cur.size());
 long long alive=0;
 auto init=[&](int *s){
    if(joined[rankn(s,k)])return;
    int t[6],n=0;
    for(B m=fixed;m;m&=m-1)t[n++]=low(m);
    for(int j=0;j<k;j++)t[n++]=s[j];
    sort(t,t+6);
    for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){
       int cost=dd[t[i]][t[j]];
       if(cost>=5)continue;
       int z[4],h=0;for(int l=0;l<6;l++)if(l!=i&&l!=j)z[h++]=t[l];
       if(cost+four[rank4(z[0],z[1],z[2],z[3])]<=5)return;
    }
    for(int j=0;j<k;j++)cur[omit(s,k,j)]|=bit(s[j]);
    alive++;
 };
 subsets(free,k,buf,0,init);
 printf("anchors %d %d; initial %lld",a,b,alive);fflush(stdout);
 for(int it=0;alive;it++){
    for(auto &m:cur)m=bigcomponents(m);
    fill(next.begin(),next.end(),B(0));
    long long remain=0;
    auto visit=[&](int *t){
       int r=rankn(t,k-1);
       for(B m=cur[r]&~(bit(t[k-2]+1)-1);m;m&=m-1){
          t[k-1]=low(m);
          int ids[5];bool ok=true;
          for(int j=0;j<k-1&&ok;j++){
             ids[j]=omit(t,k,j);ok=bool(cur[ids[j]]&bit(t[j]));
          }
          if(!ok)continue;
          next[r]|=bit(t[k-1]);
          for(int j=0;j<k-1;j++)next[ids[j]]|=bit(t[j]);
          remain++;
       }
    };
    subsets(free,k-1,buf,0,visit);
    printf(" -> %lld",remain);fflush(stdout);
    cur.swap(next);
    if(remain==alive)break;
    alive=remain;
 }
 printf("\n");fflush(stdout);
}
int main(){
 setup();
 set<pair<int,int>> pairreps;set<int> singles;
 for(int i=0;i<72;i++){
   int h=i;for(auto &p:P)h=min(h,p[i]);singles.insert(h);
   for(B m=dual[i];m;m&=m-1){
     int j=low(m);pair<int,int> q={72,72};
     for(auto &p:P)q=min(q,make_pair(min(p[i],p[j]),max(p[i],p[j])));
     pairreps.insert(q);
   }
 }
 assert(pairreps.size()==5&&singles.size()==3);
 for(auto [i,j]:pairreps)run(i,j);
 for(int i:singles)run(i,-1);
}
'''
with TemporaryDirectory() as tmp:
    p=Path(tmp)
    (p/"anchor.cpp").write_text(src)
    cc=shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3",str(p/"anchor.cpp"),"-o",str(p/"anchor")],check=True)
    subprocess.run([str(p/"anchor")],check=True,timeout=275)
```
