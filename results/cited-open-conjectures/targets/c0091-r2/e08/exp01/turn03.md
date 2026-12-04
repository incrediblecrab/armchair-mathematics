```python
from pathlib import Path
import tempfile, subprocess, zlib, base64, time
w=Path(tempfile.mkdtemp())
gen=r'''
#include <bits/stdc++.h>
using namespace std;
using U=unsigned;using L=uint64_t;
int pc(U x){return __builtin_popcount(x);}int lo(U x){return __builtin_ctz(x);}
L mix(L x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
struct G{
 U a[18]={},eq[18]={}; L c[18]={};
 void e(int x,int y){a[x]^=1u<<y;a[y]^=1u<<x;}
 L hash(int n){
  L h=0;
  for(int i=0;i<n;++i){U f=1u<<i,s=f;L t=1;
   while(f){U ns=0;int d=0;for(U q=f;q;q&=q-1){U b=a[lo(q)];ns|=b;d+=pc(b&f);}
    t=t*673+pc(f)*31+d;f=ns&~s;s|=f;}
   c[i]=t;h+=mix(t);}
  return h;}
 void cls(int n){for(int i=0;i<n;i++){eq[i]=0;for(int j=0;j<n;j++)if(c[i]==c[j])eq[i]|=1u<<j;}}
};
bool dfs(const G&A,const G&B,const U*can,U rem){
 if(!rem)return true;int x=-1,k=99;
 for(U q=rem;q;q&=q-1){int i=lo(q),p=pc(can[i]);if(p<k){k=p;x=i;if(k<=1)break;}}
 rem^=1u<<x;
 for(U opts=can[x];opts;opts&=opts-1){int y=lo(opts);U all=~(1u<<y),nxt[18];bool ok=true;
  for(U q=rem;q;q&=q-1){int i=lo(q);U ns=(A.a[x]>>i&1)?B.a[y]:~B.a[y];
   if(!(nxt[i]=can[i]&all&ns)){ok=false;break;}}
  if(ok&&dfs(A,B,nxt,rem))return true;}
 return false;}
bool iso(const G&A,const G&B,int n,int pin=-1,int to=-1){
 U can[18];for(int i=0;i<n;i++){int j=0;while(j<n&&A.c[i]!=B.c[j])j++;if(j==n)return false;can[i]=B.eq[j];}
 if(pin>=0){can[pin]&=1u<<to;if(!can[pin])return false;}
 return dfs(A,B,can,(1u<<n)-1);}
vector<G> expand(const vector<G>&prev,int n){
 unordered_map<L,vector<int>> buckets;vector<G> cur;
 for(auto&p:prev){vector<pair<int,int>>es;
  for(int i=0;i<n-2;i++)for(U q=p.a[i]&((1u<<i)-1);q;q&=q-1)es.emplace_back(i,lo(q));
  for(int i=0;i<(int)es.size();i++)for(int j=0;j<i;j++){
   auto[a,b]=es[i];auto[c,d]=es[j];
   for(auto t:{array<int,4>{a,b,c,d},{a,c,b,d},{a,d,b,c}}){
    if(t[0]==t[1]||t[2]==t[3])continue;G g=p;g.e(a,b);g.e(c,d);g.e(n-2,n-1);
    for(int k=0;k<4;k++)g.e(n-2+k/2,t[k]);
    auto&v=buckets[g.hash(n)];bool fresh=true;
    for(int id:v)if(iso(g,cur[id],n)){fresh=false;break;}
    if(fresh){g.cls(n);v.push_back(cur.size());cur.push_back(g);}
   }}}
 return cur;}
U reps(const G&g,int n){
 U ans=0,seen=0;
 for(int i=0;i<n;i++)if(!(seen>>i&1)){seen|=1u<<i;
  for(U z=g.eq[i]&~seen;z;z&=z-1)if(iso(g,g,n,i,lo(z)))seen|=1u<<lo(z);
  U allowed=((1u<<n)-1)^(1u<<i),reached=0,f=allowed&-allowed;
  while(f){reached|=f;U adj=0;for(;f;f&=f-1)adj|=g.a[lo(f)];f=adj&allowed&~reached;}
  if(reached==allowed)ans|=1u<<i;}
 return ans;}
'''
rel=r'''
using M=__uint128_t;
struct MaskHash{size_t operator()(M x)const{return mix(L(x))^mix(L(x>>64));}};
string hx(M x){string s;do{s+="0123456789abcdef"[int(x&15)];x>>=4;}while(x);reverse(s.begin(),s.end());return s;}
int ci(array<int,6>s){int d[8]={},k=0,v=0;for(int c:s){if(!d[c])d[c]=++k;v=v*6+d[c]-1;}return v;}
vector<array<int,6>> st; int ids[46656]; M tab[4096],full=0;int tr[12][87];
void words(array<int,6>s,int i,int k){if(i==6){ids[ci(s)]=st.size();if(k<=4)full|=M(1)<<st.size();st.push_back(s);return;}
 for(int c=0;c<=k;c++)if(!(i%2&&s[i-1]==c)){s[i]=c;words(s,i+1,max(k,c+1));}}
void init(){words({},0,0);assert(st.size()==87);
 array<int,3>p{0,1,2};int t=0;do{for(int r:{0,1}){for(int j=0;j<87;j++){
 array<int,6>v;for(int i=0;i<6;i++)v[i]=st[j][2*p[i/2]+((i%2)^r)];tr[t][j]=ids[ci(v)];}t++;}}while(next_permutation(p.begin(),p.end()));
 for(int h=0;h<4096;h++){int k[3]={h%16,h/16%16,h/256};for(int e=0;e<64;e++){array<int,6>s;bool ok=true;
  for(int i=0;i<3;i++){int y=e>>(2*i)&3,x=k[i]/4,b=k[i]%4;s[2*i]=x;s[2*i+1]=y;if(y==x||y==b||x==b)ok=false;}
  if(ok)tab[h]|=M(1)<<ids[ci(s)];}}}
M transform(M a,int t){M b=0;while(a){int j=L(a)?__builtin_ctzll(L(a)):64+__builtin_ctzll(L(a>>64));a&=a-1;b|=M(1)<<tr[t][j];}return b;}
struct Four{
 int n,ns[18][4]{},cs[18][7]{},dn[18]{},dc[18]{},at[3][3]{},c[18]{},colmask[18]{};
 M mask=0;
 void rec(int i,int lim){
  if(i==n){int h=0;for(int j=2;j>=0;j--){int p=c[at[j][0]],a=c[at[j][1]],b=c[at[j][2]];h=h*16+p*4+(a==b?a:6-p-a-b);}
   mask|=tab[h];return;}
  int opts=(1<<lim)-1;
  for(int k=0;k<dn[i];k++)opts&=~colmask[ns[i][k]];
  for(int k=0;k<dc[i];k+=2){int a=colmask[cs[i][k]],b=colmask[cs[i][k+1]];opts&=a==b?~a:a|b;}
  for(;opts;opts&=opts-1){int x=lo(opts);c[i]=x;colmask[i]=1<<x;rec(i+1,min(4,max(lim,x+2)));}
 }
 M run(const G&g,int N,int z){
  n=N-1;U left=((1u<<N)-1)^(1u<<z),done=0;int pos[18];
  for(int i=0;i<n;i++){
   int u=-1,best=-1;for(U l=left;l;l&=l-1){int v=lo(l);int sc=11*pc(g.a[v]&done);
    for(U q=g.a[v]&~(g.a[z]|(1u<<z));q;q&=q-1){int k=pc(g.a[lo(q)]&done);sc+=k==2?16:k==1?3:0;}
    if(sc>best){best=sc;u=v;}}
   pos[u]=i;for(U q=g.a[u]&done;q;q&=q-1)ns[i][dn[i]++]=pos[lo(q)];
   for(U q=g.a[u]&~(g.a[z]|(1u<<z));q;q&=q-1){U a=g.a[lo(q)]&done;
    if(pc(a)==2){cs[i][dc[i]++]=pos[lo(a)];cs[i][dc[i]++]=pos[lo(a&(a-1))];}}
   left^=1u<<u;done|=1u<<u;}
  int j=0;for(U q=g.a[z];q;q&=q-1){int p=lo(q);U a=g.a[p]^(1u<<z);at[j][0]=pos[p];at[j][1]=pos[lo(a)];at[j++][2]=pos[lo(a&(a-1))];}
  rec(0,1);return mask;
 }
};
'''
main=r'''
int main(int argc,char**argv){
 init(); int end=argc>1?atoi(argv[1]):18; vector<G> gs(1);
 for(int i=0;i<4;i++)for(int j=0;j<i;j++)gs[0].e(i,j);gs[0].hash(4);gs[0].cls(4);
 unordered_map<M,M,MaskHash> cache;map<M,int> totals; map<M,string> origin;
 auto start=chrono::steady_clock::now();
 for(int n=4;n<=end;n+=2){
  if(n>4)gs=expand(gs,n);cout<<"parents "<<n<<":"<<gs.size()<<endl;
  int ct=0,empty=0;for(auto&g:gs)for(U q=reps(g,n);q;q&=q-1){
   int z=lo(q);M a=Four().run(g,n,z);
   if(!cache.count(a)){M b=a;for(int t=2;t<12;t+=2)b=min(b,transform(a,t));cache[a]=b;}
   M b=cache[a];totals[b]++;if(!origin.count(b)){ostringstream ss;ss<<n<<" "<<z;for(int i=0;i<n;i++)ss<<" "<<g.a[i];origin[b]=ss.str();}
   ct++;empty+=!a;}
  vector<M> mins;for(auto [a,c]:totals)if(a){bool dom=false;for(M x:mins)if(!(x&~a)){dom=true;break;}if(!dom)mins.push_back(a);}
  int dis=0;for(int i=0;i<(int)mins.size();i++)for(int j=0;j<=i;j++)for(int t=1;t<12;t+=2)dis+=!(mins[i]&transform(mins[j],t));
  cout<<"shores "<<ct<<" empty "<<empty<<" accumulated types "<<totals.size()<<" canonical-minimal nonempty "<<mins.size()<<" disjoint-minimal matches "<<dis<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
  cout<<"mins";for(M a:mins)cout<<" "<<hx(a);cout<<endl;
  if(n==end){for(M a:mins)cout<<"origin "<<hx(a)<<" "<<origin[a]<<endl;}
 }
}
'''
(w/"s.cpp").write_text(gen+rel+main)
print("Reusable generator:",base64.b85encode(zlib.compress(gen.encode(),9)).decode(),flush=True)
print("Reusable four-solver:",base64.b85encode(zlib.compress(rel.encode(),9)).decode(),flush=True)
subprocess.run(["g++","-O3","-std=c++17","-march=native","s.cpp","-o","s"],cwd=w,check=True)
try:
    r=subprocess.run(["./s","18"],cwd=w,capture_output=True,timeout=275)
    print(r.stdout.decode(),r.stderr.decode(),r.returncode)
except subprocess.TimeoutExpired as e:
    print(e.stdout.decode() if e.stdout else "timeout before first level")
```
