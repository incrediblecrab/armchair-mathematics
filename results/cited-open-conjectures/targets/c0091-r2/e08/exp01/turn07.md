```python
from pathlib import Path
import tempfile, subprocess

src=r'''
#include <bits/stdc++.h>
using namespace std;
using U=uint32_t;using L=uint64_t;using M=__uint128_t;using Pair=pair<M,M>;
int pc(U x){return __builtin_popcount(x);} int lo(U x){return __builtin_ctz(x);}
L mix(L x){x^=x>>30;x*=0xbf58476d1ce4e5b9ull;x^=x>>27;x*=0x94d049bb133111ebull;return x^(x>>31);}
string hx(M x){string s;do{s+="0123456789abcdef"[int(x&15)];x>>=4;}while(x);reverse(s.begin(),s.end());return s;}
struct G{
 U g[16]{},eq[16]{};L c[16]{};
 void edge(int a,int b){g[a]^=1u<<b;g[b]^=1u<<a;}
 L hash(int n){
  L h=0;for(int i=0;i<n;i++){U f=1u<<i,s=f;L t=1;
   while(f){U ns=0;int d=0;for(U j=f;j;j&=j-1){U a=g[lo(j)];ns|=a;d+=pc(a&f);}
    t=t*673+pc(f)*31+d;f=ns&~s;s|=f;}c[i]=t;h+=mix(t);}return h;}
 void cls(int n){for(int i=0;i<n;i++){eq[i]=0;for(int j=0;j<n;j++)if(c[i]==c[j])eq[i]|=1u<<j;}}
};
bool dfs(const G&a,const G&b,U*v,U r){
 if(!r)return true;int x=0,best=99;for(U q=r;q;q&=q-1){int i=lo(q);if(pc(v[i])<best){x=i;best=pc(v[i]);if(best<=1)break;}}
 r^=1u<<x;for(U q=v[x];q;q&=q-1){int y=lo(q);U d[16];bool ok=true;
  for(U z=r;z;z&=z-1){int i=lo(z);d[i]=v[i]&~(1u<<y)&((a.g[x]>>i&1)?b.g[y]:~b.g[y]);if(!d[i]){ok=false;break;}}
  if(ok&&dfs(a,b,d,r))return true;}return false;
}
bool iso(const G&a,const G&b,int n,int v=-1,int w=-1){
 U c[16];for(int i=0;i<n;i++){int j=0;while(j<n&&a.c[i]!=b.c[j])j++;if(j==n)return false;c[i]=b.eq[j];}
 if(v>=0)c[v]&=1u<<w;return dfs(a,b,c,(1u<<n)-1);
}
vector<G> expand(const vector<G>&prev,int n){
 unordered_map<L,vector<int>> buckets;vector<G> out;
 for(auto&g:prev){vector<pair<int,int>>edges;for(int i=0;i<n-2;i++)for(U q=g.g[i]&((1u<<i)-1);q;q&=q-1)edges.emplace_back(i,lo(q));
  for(int i=0;i<(int)edges.size();i++)for(int j=0;j<i;j++){
   auto[a,b]=edges[i];auto[c,d]=edges[j];
   for(array<int,4> t:{array<int,4>{a,b,c,d},{a,c,b,d},{a,d,b,c}}){if(t[0]==t[1]||t[2]==t[3])continue;
    G h=g;h.edge(a,b);h.edge(c,d);h.edge(n-2,n-1);for(int k=0;k<4;k++)h.edge(t[k],n-2+k/2);
    auto&v=buckets[h.hash(n)];bool fresh=true;for(int id:v)if(iso(h,out[id],n)){fresh=false;break;}
    if(fresh){h.cls(n);v.push_back(out.size());out.push_back(h);}
   }}}
 return out;
}
U reps(const G&g,int n){
 U s=0,r=0;for(int i=0;i<n;i++)if(!(s>>i&1)){s|=1u<<i;
  for(U q=g.eq[i]&~s;q;q&=q-1)if(iso(g,g,n,i,lo(q)))s|=1u<<lo(q);
  U use=((1u<<n)-1)^(1u<<i),reached=0,f=use&-use;
  while(f){reached|=f;U a=0;for(;f;f&=f-1)a|=g.g[lo(f)];f=a&use&~reached;}
  if(reached==use)r|=1u<<i;}return r;
}

array<array<int,6>,87> st;int words=0,id[46656],w[12],permmap[6][87],nc[87];
M rule[2][87][87][87];
int code(int a,int b,int c,int d,int e,int f){
 int u[12]{},k=0,v=0;for(int i:{a,b,c,d,e,f}){if(!u[i])u[i]=++k;v=v*6+u[i]-1;}return v;
}
void genw(int i,int n,int ext=-1){
 if(i==6&&ext<0){ext=words++;nc[ext]=n;copy(w,w+6,st[ext].begin());id[code(w[0],w[1],w[2],w[3],w[4],w[5])]=ext;return;}
 if(i==12){
  int a=id[code(w[0],w[1],w[11],w[10],w[6],w[7])],b=id[code(w[2],w[3],w[7],w[6],w[8],w[9])],
      c=id[code(w[4],w[5],w[9],w[8],w[10],w[11])];
  rule[1][ext][a][b]|=M(1)<<c;if(n<=4)rule[0][ext][a][b]|=M(1)<<c;return;}
 for(int j=0;j<=n;j++)if(!(i%2&&w[i-1]==j)){w[i]=j;genw(i+1,max(n,j+1),ext);}
}
void init(){
 genw(0,0);assert(words==87);
 for(int e=0;e<87;e++){copy(st[e].begin(),st[e].end(),w);genw(6,nc[e],e);}
 array<int,3>p{0,1,2};int t=0;do{
  for(int e=0;e<87;e++){auto s=st[e];permmap[t][e]=id[code(s[2*p[0]],s[2*p[0]+1],s[2*p[1]],s[2*p[1]+1],s[2*p[2]],s[2*p[2]+1])];}
  t++;}while(next_permutation(p.begin(),p.end()));
}
int bit(M x){return L(x)?__builtin_ctzll(L(x)):64+__builtin_ctzll(L(x>>64));}
M tf(M a,int t){M b=0;for(;a;a&=a-1)b|=M(1)<<permmap[t][bit(a)];return b;}
Pair tf(Pair v,int t){return {tf(v.first,t),tf(v.second,t)};}
map<Pair,pair<Pair,int>> canon_cache;
pair<Pair,int> canon(Pair p){
 auto it=canon_cache.find(p);if(it!=canon_cache.end())return it->second;
 Pair best=p;int orient=0;for(int t=1;t<6;t++){Pair v=tf(p,t);if(v<best){best=v;orient=t;}}
 return canon_cache[p]={best,orient};
}

// Solve each prescribed boundary partition directly, with either four colours or
// one possible class per variable. Previously unused colours are interchangeable.
struct Pin{
 int n,deg[19]{},adj[19][4]{},cnt[19]{},other[19][6]{},val[19]{},cap;
 Pin(const G&g,int N,int z){
  n=N+2;int order[19]{},pos[19]{},j=0;U tri[16]{},ns[19]{};
  for(int i=0;i<N;i++)if(i!=z){tri[i]=g.g[i];if(tri[i]>>z&1){
    order[2*j]=i;order[2*j+1]=N+j;tri[i]^=(1u<<z)|(1u<<(N+j));ns[N+j]=1u<<i;j++;}ns[i]=tri[i];}
  U done=0,all=((1u<<(N+3))-1)^(1u<<z);
  for(int k=0;k<n;k++){
   if(k>=6){int best=-1;
    for(U q=all&~done;q;q&=q-1){int i=lo(q),sc=10*pc(ns[i]&done);
     for(U h=ns[i]&((1u<<N)-1);h;h&=h-1){int a=pc(tri[lo(h)]&done);sc+=a==2?16:a==1?3:0;}
     if(sc>best){best=sc;order[k]=i;}}}
   int i=order[k];pos[i]=k;
   for(U q=ns[i]&done;q;q&=q-1)adj[k][deg[k]++]=pos[lo(q)];
   for(U q=ns[i]&((1u<<N)-1);q;q&=q-1){U h=tri[lo(q)]&done;if(pc(h)==2){
    other[k][cnt[k]++]=pos[lo(h)];other[k][cnt[k]++]=pos[lo(h&(h-1))];}}
   done|=1u<<i;
  }assert(done==all);
 }
 U opts(int k,U mask){
  for(int j=0;j<deg[k];j++)mask&=~val[adj[k][j]];
  for(int j=0;j<cnt[k];j+=2){int a=val[other[k][j]],b=val[other[k][j+1]];mask&=a==b?~a:a|b;}
  return mask;
 }
 bool rec(int k,int classes){
  if(k==n)return true;U h=opts(k,(1u<<min(cap,classes+1))-1);
  for(;h;h&=h-1){int x=lo(h);val[k]=1u<<x;if(rec(k+1,max(classes,x+1)))return true;}return false;
 }
 Pair run(){
  Pair ans{};for(int e=0;e<87;e++){bool ok=true;
   for(int i=0;i<6;i++){val[i]=1<<st[e][i];if(!opts(i,val[i])){ok=false;break;}}
   if(!ok)continue;
   cap=4;bool four=nc[e]<=4&&rec(6,nc[e]);
   if(four)ans.first|=M(1)<<e;cap=n;
   if(four||rec(6,nc[e]))ans.second|=M(1)<<e;
  }return ans;
 }
};

struct Or{Pair p;int id,t;};
using Look=array<array<M,87>,2>;
map<pair<Pair,Pair>,Look> lookcache;
const Look& look(Pair a,Pair b){
 auto key=make_pair(a,b);auto [it,fresh]=lookcache.try_emplace(key);if(!fresh)return it->second;
 for(int k=0;k<2;k++)for(int e=0;e<87;e++){
  M val=0,B=k?b.second:b.first;
  for(M j=k?a.second:a.first;j;j&=j-1){auto row=rule[k][e][bit(j)];for(M h=B;h;h&=h-1)val|=row[bit(h)];}
  it->second[k][e]=val;
 }return it->second;
}
Pair triangle(const Look& d,Pair c){
 Pair r{};for(int e=0;e<87;e++){if(d[0][e]&c.first)r.first|=M(1)<<e;if(d[1][e]&c.second)r.second|=M(1)<<e;}
 return r;
}
int main(){
 init();vector<G> gs(1);
 for(int i=0;i<4;i++)for(int j=0;j<i;j++)gs[0].edge(i,j);gs[0].hash(4);gs[0].cls(4);
 const int counts[]={1,2,5,19,85,509,4060};
 vector<vector<Or>> bysize(22);map<Pair,int> index;set<Pair> alltri;
 ofstream rebuild("rebuild.txt");
 for(int n=3;n<=21;n+=2){
  map<Pair,string> fresh;int shores=0;set<Pair> seed,products;L jobs=0;
  if(n<=15){
   int N=n+1;if(n>3)gs=expand(gs,N);assert((int)gs.size()==counts[(n-3)/2]);
   for(auto&g:gs)for(U q=reps(g,N);q;q&=q-1){
    shores++;int z=lo(q);auto [p,t]=canon(Pin(g,N,z).run());seed.insert(p);
    if(!index.count(p)&&!fresh.count(p)){ostringstream x;x<<"S "<<N<<" "<<z<<" "<<t;for(int i=0;i<N;i++)x<<" "<<g.g[i];fresh[p]=x.str();}
   }
  }
  for(int i=3;i*3<=n;i+=2)for(int j=i;i+2*j<=n;j+=2){
   int h=n-i-j;
   for(auto&a:bysize[i])for(auto&b:bysize[j]){auto&d=look(a.p,b.p);
    for(auto&c:bysize[h]){
     jobs++;auto [p,t]=canon(triangle(d,c.p));products.insert(p);alltri.insert(p);
     if(!index.count(p)&&!fresh.count(p)){
      ostringstream x;x<<"T "<<t<<" "<<a.id<<" "<<a.t<<" "<<b.id<<" "<<b.t<<" "<<c.id<<" "<<c.t;fresh[p]=x.str();
     }
    }
   }
  }
  for(auto&[p,s]:fresh){int id=index.size();index[p]=id;
   rebuild<<id<<" "<<n<<" "<<hx(p.first)<<" "<<hx(p.second)<<" "<<s<<"\n";
   set<Pair> seen;for(int t=0;t<6;t++){Pair x=tf(p,t);if(seen.insert(x).second)bysize[n].push_back({x,id,t});}
  }
  int strict=0,empty=0;for(auto p:products){strict+=p.first!=p.second;empty+=p.first==0;assert(p.first||!p.second);}
  cout<<"order "<<n<<" connected seed shores "<<shores<<" seed pairs "<<seed.size()<<" oriented products "<<jobs
      <<" product pairs "<<products.size()<<" strict/empty "<<strict<<"/"<<empty<<" cumulative product pairs "<<alltri.size()
      <<" new pairs incl seeds "<<fresh.size()<<" cumulative combined pairs "<<index.size()<<endl;
 }
 rebuild.close();
}
'''
with tempfile.TemporaryDirectory() as d:
    p=Path(d);(p/"both.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","-mpopcnt","both.cpp","-o","both"],cwd=p,check=True)
    try:
        r=subprocess.run(["./both"],cwd=p,capture_output=True,timeout=275)
        print(r.stdout.decode(),r.stderr.decode(),r.returncode,flush=True)
        if r.returncode==0:
            import hashlib
            blob=(p/"rebuild.txt").read_bytes()
            print("Reconstruction manifest:",len(blob.splitlines()),"records; SHA256",hashlib.sha256(blob).hexdigest())
            print("First new relation whose minimum-order realizer is a triangle:",
                  next((s for s in blob.decode().splitlines() if " T " in s),"none"))
    except subprocess.TimeoutExpired as e:
        print((e.stdout or b'').decode(),"timeout")
```
