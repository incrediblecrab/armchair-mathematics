```python
from pathlib import Path
import tempfile, subprocess, base64, zlib, hashlib, time

source=r'''
#include <bits/stdc++.h>
using namespace std;
using U=uint32_t;using L=uint64_t;using M=__uint128_t;using Pair=pair<M,M>;
int pc(U x){return __builtin_popcount(x);}int lo(U x){return __builtin_ctz(x);}
L mix(L x){x^=x>>30;x*=0xbf58476d1ce4e5b9ull;x^=x>>27;x*=0x94d049bb133111ebull;return x^(x>>31);}
struct G{
 U g[18]{},cl[18]{};L c[18]{};
 void e(int x,int y){g[x]^=1u<<y;g[y]^=1u<<x;}
 L hash(int n){
  L h=0;for(int i=0;i<n;i++){U f=1u<<i,s=f;L t=1;
   while(f){U ns=0;int d=0;for(U q=f;q;q&=q-1){U a=g[lo(q)];ns|=a;d+=pc(a&f);}
    t=t*673+pc(f)*31+d;f=ns&~s;s|=f;}c[i]=t;h+=mix(t);}return h;}
 void cls(int n){for(int i=0;i<n;i++){cl[i]=0;for(int j=0;j<n;j++)if(c[i]==c[j])cl[i]|=1u<<j;}}
};
bool dfs(const G&a,const G&b,const U*v,U r){
 if(!r)return true;int x=0,best=99;for(U q=r;q;q&=q-1){int i=lo(q);if(pc(v[i])<best){x=i;best=pc(v[i]);if(best<=1)break;}}
 r^=1u<<x;for(U q=v[x];q;q&=q-1){int y=lo(q);U d[18];bool ok=true;
  for(U z=r;z;z&=z-1){int i=lo(z);d[i]=v[i]&~(1u<<y)&((a.g[x]>>i&1)?b.g[y]:~b.g[y]);if(!d[i]){ok=false;break;}}
  if(ok&&dfs(a,b,d,r))return true;}return false;
}
bool iso(const G&a,const G&b,int n,int v=-1,int w=-1){
 U c[18];for(int i=0;i<n;i++){int j=0;while(j<n&&a.c[i]!=b.c[j])j++;if(j==n)return false;c[i]=b.cl[j];}
 if(v>=0)c[v]&=1u<<w;return dfs(a,b,c,(1u<<n)-1);
}
vector<G> expand(const vector<G>&prev,int n){
 unordered_map<L,vector<int>> buckets;vector<G> out;
 for(auto&g:prev){vector<pair<int,int>>edges;for(int i=0;i<n-2;i++)for(U q=g.g[i]&((1u<<i)-1);q;q&=q-1)edges.emplace_back(i,lo(q));
  for(int i=0;i<(int)edges.size();i++)for(int j=0;j<i;j++){
   auto[a,b]=edges[i];auto[c,d]=edges[j];
   for(array<int,4> t:{array<int,4>{a,b,c,d},{a,c,b,d},{a,d,b,c}}){if(t[0]==t[1]||t[2]==t[3])continue;
    G h=g;h.e(a,b);h.e(c,d);h.e(n-2,n-1);for(int k=0;k<4;k++)h.e(t[k],n-2+k/2);
    auto&v=buckets[h.hash(n)];bool fresh=true;for(int id:v)if(iso(h,out[id],n)){fresh=false;break;}
    if(fresh){h.cls(n);v.push_back(out.size());out.push_back(h);}
   }}}
 return out;
}
U reps(const G&g,int n){
 U s=0,r=0;for(int i=0;i<n;i++)if(!(s>>i&1)){s|=1u<<i;
  for(U q=g.cl[i]&~s;q;q&=q-1)if(iso(g,g,n,i,lo(q)))s|=1u<<lo(q);
  U use=((1u<<n)-1)^(1u<<i),reached=0,f=use&-use;
  while(f){reached|=f;U a=0;for(;f;f&=f-1)a|=g.g[lo(f)];f=a&use&~reached;}
  if(reached==use)r|=1u<<i;}return r;
}

array<array<int,6>,87> st;int words=0,id[46656],w[6],pm[6][87],nc[87];
M tab[6][11][256];
int code(array<int,6>s){
 int a[6]{},n=0,z=0;for(int i:s){if(!a[i])a[i]=++n;z=6*z+a[i]-1;}return z;
}
void genw(int i,int n){if(i==6){nc[words]=n;copy(w,w+6,st[words].begin());id[code(st[words])]=words;words++;return;}
 for(int j=0;j<=n;j++)if(!(i%2&&w[i-1]==j)){w[i]=j;genw(i+1,max(n,j+1));}}
void init(){genw(0,0);assert(words==87);
 array<int,3>p{0,1,2};int t=0;do{
  for(int i=0;i<87;i++){auto s=st[i];for(int j=0;j<6;j++)s[j]=st[i][2*p[j/2]+j%2];pm[t][i]=id[code(s)];}
  for(int k=0;k<11;k++)for(int b=1;b<256;b++){
   int i=8*k+lo(b);tab[t][k][b]=tab[t][k][b&(b-1)]|(i<87?M(1)<<pm[t][i]:0);}
  t++;}while(next_permutation(p.begin(),p.end()));}
M tf(M a,int t){M b=0;for(int i=0;i<11;i++){b|=tab[t][i][int(a&255)];a>>=8;}return b;}
struct Pin{
 int n,deg[21]{},adj[21][3]{},cnt[21]{},other[21][6]{},val[21]{},cap;
 Pin(const G&g,int N,int z){
  n=N+2;int order[21]{},pos[21]{},j=0;U tri[18]{},ns[21]{};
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
string hx(M x){string s;do{s+="0123456789abcdef"[int(x&15)];x>>=4;}while(x);reverse(s.begin(),s.end());return s;}
int main(int argc,char**argv){
 init();int firstN=atoi(argv[1]),firstId=atoi(argv[2]);double deadline=atof(argv[3]);
 auto start=chrono::steady_clock::now();auto secs=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
 vector<G> gs(1);for(int i=0;i<4;i++)for(int j=0;j<i;j++)gs[0].e(i,j);gs[0].hash(4);gs[0].cls(4);
 const int counts[]={1,2,5,19,85,509,4060,41301};set<Pair> seen;
 for(int n=4;n<=18;n+=2){
  if(n>4)gs=expand(gs,n);assert((int)gs.size()==counts[n/2-2]);if(n<firstN)continue;
  set<Pair> level;long long shores=0;int first=n==firstN?firstId:0;
  for(int i=first;i<(int)gs.size();i++){
   if((i%32)==0&&secs()>deadline){cout<<"STOP "<<n<<" "<<i<<" finished shores "<<shores<<endl;return 0;}
   for(U q=reps(gs[i],n);q;q&=q-1){
    int z=lo(q);auto [a,b]=Pin(gs[i],n,z).run();Pair best{a,b};int t=0;
    for(int u=1;u<6;u++){Pair h{tf(a,u),tf(b,u)};if(h<best){best=h;t=u;}}
    level.insert(best);if(seen.insert(best).second){
     cout<<"S "<<hx(best.first)<<" "<<hx(best.second)<<" "<<n<<" "<<i<<" "<<z<<" "<<t<<"\n";}
    shores++;
   }
  }
  cout<<"level "<<n<<" parent interval ["<<first<<","<<gs.size()<<") shores "<<shores<<" relation pairs "<<level.size()
      <<" cumulative "<<seen.size()<<" seconds "<<secs()<<endl;
 }
}
'''
with tempfile.TemporaryDirectory() as d:
    p=Path(d);(p/"seed.cpp").write_text(source)
    subprocess.run(["g++","-O3","-std=c++17","-mpopcnt","seed.cpp","-o","seed"],cwd=p,check=True)
    r=subprocess.run(["./seed","4","0","265"],cwd=p,capture_output=True,text=True,timeout=280,check=True)
rows=[]
for line in r.stdout.splitlines():
    if not line.startswith("S "):
        print(line)
        continue
    _,a,b,n,i,z,t=line.split()
    rows.append((int(a,16),int(b,16),int(n),int(i),int(z),int(t)))
rows.sort()
# The two-column inventory is column-major, sorted by four mask. The source
# reconstructs the recorded parent ID and oriented deletion deterministically.
cols=[b"".join(v.to_bytes(11,"little") for v in column)
      for column in ([r[0] for r in rows],[r[1]^r[0] for r in rows])]
cols.append(bytes(r[2]-1 for r in rows))
short=b"".join(cols)
manifest=b"".join(a.to_bytes(11,"little")+b.to_bytes(11,"little")+bytes([n,z,t])+i.to_bytes(2,"little") for a,b,n,i,z,t in rows)
print("Reconstruction records",len(rows),"SHA256",hashlib.sha256(manifest).hexdigest())
print("Seed mask-pair/minimum-order inventory:",base64.b85encode(zlib.compress(short,9)).decode())
```
