```python
import os, subprocess, tempfile
from shutil import which

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using Tri=array<int,3>;
using U=uint64_t;
constexpr int K=14;
inline int bit(int x){return 1<<x;}
inline int pc(int x){return __builtin_popcount((unsigned)x);}
inline int lo(int x){return __builtin_ctz((unsigned)x);}
struct Map {int n=0,f=0; Tri t[26];};
struct Inc {
  int N[K]={}, face[K][K], rot[2][K][K], deg[K];
  Inc(const Map& g){
    for(int i=0;i<g.f;i++)for(int j=0;j<3;j++){
      int u=g.t[i][j],v=g.t[i][(j+1)%3],w=g.t[i][(j+2)%3];
      face[u][v]=i; N[u]|=bit(v); rot[0][u][v]=w; rot[1][u][w]=v;
    }
    for(int v=0;v<g.n;v++)deg[v]=pc(N[v]);
  }
};
// An oriented root dart and a traversal direction determine a BFS labeling.
string key(const Map& g){
  Inc I(g); U sig[K]; int n=g.n;
  for(int v=0;v<n;v++){
    U z=U(I.deg[v])<<56;
    for(int R=I.N[v];R;R&=R-1)z+=U(1)<<(4*I.deg[lo(R)]);
    sig[v]=z;
  }
  pair<int,U> rare={n+1,0};
  for(int v=0;v<n;v++){
    int c=0; for(int w=0;w<n;w++)c+=sig[w]==sig[v];
    rare=min(rare,make_pair(c,sig[v]));
  }
  string best;
  for(int v=0;v<n;v++)if(sig[v]==rare.second){
    U least=~U(0);
    for(int R=I.N[v];R;R&=R-1)least=min(least,sig[lo(R)]);
    for(int R=I.N[v];R;R&=R-1){
      int w=lo(R); if(sig[w]!=least)continue;
      for(int dir=0;dir<2;dir++){
        int id[K],seq[K],from[K],used=bit(v),sz=1;
        seq[0]=v; from[0]=w; id[v]=0; string s(2*n,0);
        for(int i=0;i<sz;i++){
          int u=seq[i],a=from[i],b=a,row=0;
          do{
            if(!(used&bit(b))){
              id[b]=sz; seq[sz]=b; from[sz++]=u; used|=bit(b);
            }
            row|=bit(id[b]); b=I.rot[dir][u][b];
          }while(b!=a);
          s[2*i]=row&255; s[2*i+1]=row>>8;
        }
        assert(sz==n); if(best.empty()||s<best)best=s;
      }
    }
  }
  return best;
}
vector<Map> next_level(const vector<Map>& parents){
  vector<Map> out; unordered_set<string> seen;
  for(const Map& g:parents){
    Inc I(g);
    auto expand=[&](int S,int k){
      int delta[K]={},bd[K],B=0;
      for(int Z=S;Z;Z&=Z-1){
        const Tri& t=g.t[lo(Z)];
        for(int j=0;j<3;j++){
          int u=t[j],v=t[(j+1)%3];
          if(S&bit(I.face[v][u]))delta[u]--;
          else{
            if(B&bit(u))return;
            bd[u]=v; B|=bit(u); delta[u]++;
          }
        }
      }
      if(pc(B)!=k)return;
      for(int v=0;v<g.n;v++)if(I.deg[v]+delta[v]<k)return;
      int R=B,u=lo(B);
      while(R&bit(u)){R^=bit(u);u=bd[u];}
      if(R||u!=lo(B))return;
      Map h; h.n=g.n+1;
      for(int i=0;i<g.f;i++)if(!(S&bit(i)))h.t[h.f++]=g.t[i];
      for(int Z=B;Z;Z&=Z-1){int v=lo(Z);h.t[h.f++]={v,bd[v],g.n};}
      assert(h.f==2*h.n-4);
      if(seen.insert(key(h)).second)out.push_back(h);
    };
    for(int i=0;i<g.f;i++){
      expand(bit(i),3); int nb[3];
      for(int j=0;j<3;j++){
        nb[j]=I.face[g.t[i][(j+1)%3]][g.t[i][j]];
        if(i<nb[j])expand(bit(i)|bit(nb[j]),4);
      }
      for(int j=0;j<3;j++)expand(bit(i)|bit(nb[j])|bit(nb[(j+1)%3]),5);
    }
  }
  return out;
}
const int P[4][4]={{0,1,0,1},{0,1,0,2},{0,1,2,1},{0,1,2,3}};
struct Search {
  int cs[4],order[K],earlier[K],ends[K][K],ne[K]={},nf=0;
  inline int colors(int V)const{
    return bool(cs[0]&V)+2*bool(cs[1]&V)+4*bool(cs[2]&V)+8*bool(cs[3]&V);
  }
  bool solve(int d){
    if(d==nf)return true;
    int avail=15^colors(earlier[d]),vbit=bit(order[d]);
    for(int j=0;j<ne[d]&&avail;j++){
      int present=colors(ends[d][j]);
      if(pc(present)<2)return false;
      if(pc(present)==2)avail&=~present;
    }
    for(;avail;avail&=avail-1){
      int c=lo(avail); cs[c]|=vbit;
      if(solve(d+1))return true;
      cs[c]^=vbit;
    }
    return false;
  }
};
int signature(int n,int active,const int *N,Tri first,int y){
  int q[]={first[0],first[1],first[2],y};
  int Q=0; for(int v:q)Q|=bit(v);
  int free=active^Q,ban[K]={},high[K],nh=0;
  for(int R=free;R;R&=R-1){
    int T=N[lo(R)];
    if(pc(T)>3)high[nh++]=T;
    else for(int Z=T;Z;Z&=Z-1){int w=lo(Z);ban[w]|=T^bit(w);}
  }
  Search S; int pos[K]; fill(pos,pos+n,-1);
  for(int R=free;R;){
    int best=-1,score=-1;
    for(int Z=R;Z;Z&=Z-1){
      int w=lo(Z),s=16*pc(ban[w]&~R)+pc(ban[w]&R);
      if(s>score)score=s,best=w;
    }
    int d=S.nf++;pos[best]=d;S.order[d]=best;S.earlier[d]=ban[best]&~R;
    R^=bit(best);
  }
  bool quadDemand=false;
  for(int j=0;j<nh;j++){
    int T=high[j],d=-1;
    for(int R=T&free;R;R&=R-1)d=max(d,pos[lo(R)]);
    if(d<0){assert(T==Q);quadDemand=true;}
    else S.ends[d][S.ne[d]++]=T^bit(S.order[d]);
  }
  int sig=0;
  for(int k=0;k<4;k++){
    if((k==0&&quadDemand) || (P[k][0]==P[k][2]&&(ban[q[0]]&bit(q[2]))) ||
       (P[k][1]==P[k][3]&&(ban[q[1]]&bit(q[3]))))continue;
    fill(S.cs,S.cs+4,0);
    for(int i=0;i<4;i++)S.cs[P[k][i]]|=bit(q[i]);
    if(S.solve(0)){
      for(int R=free;R;R&=R-1){int T=N[lo(R)]; assert(pc(S.colors(T))>=min(3,pc(T)));}
      sig|=bit(k);
    }
  }
  if(n<=8 || !(sig&7) || !(sig&11) || !(sig&13)){
    // Independent enumeration with no pruning and only the four corner colors fixed.
    int direct=0,fs=pc(free);
    for(int k=0;k<4;k++){
      for(int z=0;z<(1<<(2*fs));z++){
        int c[K];
        for(int i=0;i<4;i++)c[q[i]]=P[k][i];
        int j=z;
        for(int R=free;R;R&=R-1){c[lo(R)]=j&3;j>>=2;}
        bool good=true;
        for(int R=free;R&&good;R&=R-1){
          int T=N[lo(R)],mask=0;
          for(int Z=T;Z;Z&=Z-1)mask|=bit(c[lo(Z)]);
          good=pc(mask)>=min(3,pc(T));
        }
        if(good){direct|=bit(k);break;}
      }
    }
    assert(direct==sig);
  }
  return sig;
}
int main(){
  auto start=chrono::steady_clock::now();
  auto seconds=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
  Map tet;tet.n=tet.f=4;
  tet.t[0]={0,1,2};tet.t[1]={0,3,1};tet.t[2]={0,2,3};tet.t[3]={1,3,2};
  vector<Map> level={tet};
  const int counts[]={1,1,2,5,14,50,233,1249,7595,49566};
  for(int n=5;n<=13;n++){
    level=next_level(level);
    cout<<"sphere size "<<n<<" generated "<<level.size()<<" t="<<seconds()<<endl;
    assert(int(level.size())==counts[n-4]);
    long long hist[16]={},disks=0; int done=0;
    for(const Map& g:level){
      if(seconds()>274)break;
      Inc I(g);int all=bit(n)-1;
      for(int p=0;p<n;p++){
        int active=all^bit(p),N[K]; disks++;
        for(int v=0;v<n;v++)N[v]=I.N[v]&active;
        for(int u=0;u<n;u++)if(u!=p){
          for(int R=N[u]&~(bit(u+1)-1);R;R&=R-1){
            int v=lo(R),x=I.rot[0][u][v],y=I.rot[1][u][v];
            if(x==p||y==p)continue;
            int m=signature(n,active,N,{u,x,v},y);
            int swap=(m&9)|((m&2)<<1)|((m&4)>>1);
            hist[m]++;hist[swap]++;
            if(!(m&7)||!(m&11)||!(swap&11)){
              cout<<"CANDIDATE sphere oriented faces";
              for(int i=0;i<g.f;i++){auto t=g.t[i];cout<<" ("<<t[0]<<","<<t[1]<<","<<t[2]<<")";}
              cout<<" remove vertex "<<p<<" delete edge "<<u<<" "<<v
                  <<" cyclic corners "<<u<<" "<<x<<" "<<v<<" "<<y<<" mask "<<m<<endl;
              return 0;
            }
          }
        }
      }
      done++;
    }
    cout<<"frame size "<<n-1<<" spheres processed "<<done<<" marked disks "<<disks<<" oriented masks";
    for(int j=0;j<16;j++)if(hist[j])cout<<" "<<j<<":"<<hist[j];
    cout<<" t="<<seconds()<<endl;
    if(done!=(int)level.size())break;
  }
}
'''
with tempfile.TemporaryDirectory() as d:
    exe=os.path.join(d,'census')
    subprocess.run([which('g++') or which('clang++'),'-O3','-march=native','-std=c++17',
                    '-x','c++','-','-o',exe],input=src,text=True,check=True)
    subprocess.run([exe],check=True)
```
