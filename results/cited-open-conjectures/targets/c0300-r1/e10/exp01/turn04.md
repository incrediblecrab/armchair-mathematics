```python
from pathlib import Path
import tempfile, subprocess, time, zlib, base64, hashlib, struct
from collections import Counter
import numpy as np

start = time.monotonic()
w = Path(tempfile.mkdtemp(prefix="port4-",dir=".")).resolve()
gen = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using M=unsigned;using U=uint64_t;using G=array<uint16_t,16>;
int pc(M a){return __builtin_popcount(a);} int ix(M a){return __builtin_ctz(a);}
M bt(int i){return 1u<<i;}
void edge(G&g,int u,int v){g[u]|=bt(v);g[v]|=bt(u);}
struct Key{U l,h; bool operator==(Key b)const{return l==b.l&&h==b.h;}};
struct Hash{size_t operator()(Key a)const{U x=a.l+0x9e3779b97f4a7c15ull*(1+a.h);
 x=(x^(x>>30))*0xbf58476d1ce4e5b9ull;x=(x^(x>>27))*0x94d049bb133111ebull;return x^(x>>31);}};
struct Part{M c[16];int k;};
void canon(const G&g,Part p,M split,Key&best){
 M queue[17]={split};int end=1;
 for(int q=0;q<end;q++)for(int i=0;i<p.k;i++){
  M c=p.c[i];if(!(c&(c-1)))continue;M v[4]={},s[4];int k=0,large=0;
  for(M a=c;a;a&=a-1)v[pc(g[ix(a)]&queue[q])]|=a&-a;
  for(M a:v)if(a){s[k]=a;if(k&&pc(a)>pc(s[large]))large=k;k++;}
  if(k==1)continue;
  move_backward(p.c+i+1,p.c+p.k,p.c+p.k+k-1);
  for(int j=0;j<k;j++){p.c[i+j]=s[j];if(j!=large)queue[end++]=s[j];}
  p.k+=k-1;i+=k-1;
 }
 int t=-1,bsize=17;
 for(int i=0;i<p.k;i++){int k=pc(p.c[i]);if(k>1&&k<bsize){bsize=k;t=i;}}
 if(t<0){
  int pos[16];Key a{0,0};for(int i=0;i<p.k;i++)pos[ix(p.c[i])]=i;
  for(int i=0;i<p.k;i++){int v=ix(p.c[i]);
   for(M s=g[v]&(bt(v)-1);s;s&=s-1){int j=pos[ix(s)],m=max(i,j),z=m*(m-1)/2+min(i,j);
    (z<64?a.l:a.h)|=U(1)<<(z%64);}}
  if(a.h<best.h||(a.h==best.h&&a.l<best.l))best=a;return;
 }
 M cell=p.c[t],tried=0;
 for(M s=cell;s;s&=s-1){M v=s&-s;bool twin=false;
  for(M z=tried;z;z&=z-1){M a=z&-z;if(!((g[ix(v)]^g[ix(a)])&~(v|a))){twin=true;break;}}
  if(twin)continue;tried|=v;Part f=p;move_backward(f.c+t+1,f.c+f.k,f.c+f.k+1);
  f.k++;f.c[t]=v;f.c[t+1]=cell^v;canon(g,f,v,best);
 }
}
Key key(const G&g,M live){
 Part p{};p.k=1;p.c[0]=live;Key a{~U(0),~U(0)};canon(g,p,live,a);return a;
}
unordered_set<Key,Hash> yes,no;
bool planar(G g,int n){
 M live=bt(n)-1;for(bool change=true;change;){change=false;
  for(M s=live;s;s&=s-1){int v=ix(s);M a=g[v];if(pc(a)>2)continue;
   for(M r=a;r;r&=r-1)g[ix(r)]&=~bt(v);
   if(pc(a)==2)edge(g,ix(a),ix(a&(a-1)));live^=bt(v);change=true;
  }}
 int d=pc(live);if(d<=4)return true;
 G compact{};int idx[16],vs[16],nb[16][3],rev[48];int k=0;
 for(M s=live;s;s&=s-1){idx[ix(s)]=k;vs[k++]=ix(s);}
 for(int i=0;i<d;i++){int j=0;for(M a=g[vs[i]];a;a&=a-1){
  int dest=idx[ix(a)];nb[i][j++]=dest;compact[i]|=bt(dest);}}
 Key code=key(compact,bt(d)-1);
 if(yes.count(code))return true;if(no.count(code))return false;
 for(int i=0;i<d;i++)for(int j=0;j<3;j++){
  int u=nb[i][j],z=0;while(nb[u][z]!=i)z++;rev[3*i+j]=3*u+z;}
 for(M rot=0;rot<bt(d);rot+=2){
  U darts=(U(1)<<(3*d))-1;int faces=0;
  while(darts){int e=__builtin_ctzll(darts),start=e;faces++;
   do{darts^=U(1)<<e;int a=rev[e],u=a/3;e=3*u+(a%3+1+int((rot>>u)&1))%3;}while(e!=start);}
  if(faces==2+d/2){yes.insert(code);return true;}
 }
 no.insert(code);return false;
}
vector<G>L[17];unordered_set<Key,Hash>seen;int n;
void put(G g,bool safe){if(seen.insert(key(g,bt(n)-1)).second&&(safe||planar(g,n)))L[n].push_back(g);}
pair<M,M> prof(const G&g,int k){M p=0,l=0;
 for(int i=0;i<k;i++){int d=pc(g[i]);if(d<3)p|=bt(i);if(d==1)l|=bt(i);}return {p,l};}
void generate(int stop){L[1].push_back(G{});for(n=2;n<=stop;n++){seen.clear();
 for(auto&g:L[n-1]){auto [p,l]=prof(g,n-1);
  for(M a=p;a;a&=a-1){G h=g;edge(h,ix(a),n-1);put(h,true);}
  if(pc(l)<=2)for(M a=p;a;a&=a-1){int v=ix(a);for(M b=(a&(a-1))&~g[v];b;b&=b-1){
   int w=ix(b);if(l&~(bt(v)|bt(w)))continue;G h=g;edge(h,v,n-1);edge(h,w,n-1);put(h,false);}}
  if(!l&&pc(p)==3&&!(n%2)){bool ok=true;G h=g;
   for(M a=p;a;a&=a-1){if(g[ix(a)]&p)ok=false;edge(h,ix(a),n-1);}if(ok)put(h,false);}
 }
 for(int i=2;i<=n-1-i;i++){int j=n-1-i;
  for(size_t x=0;x<L[i].size();x++){const G&g=L[i][x];auto[p,l]=prof(g,i);
   if(pc(l)>1||!p)continue;if(l)p=l;
   for(size_t y=(i==j?x:0);y<L[j].size();y++){const G&h=L[j][y];auto[q,m]=prof(h,j);
    if(pc(m)>1||!q)continue;if(m)q=m;G f=g;for(int z=0;z<j;z++)f[i+z]=h[z]<<i;
    for(M a=p;a;a&=a-1)for(M b=q;b;b&=b-1){G t=f;edge(t,n-1,ix(a));edge(t,n-1,i+ix(b));put(t,true);}
   }}}
 if(n>=14){cerr<<"generated "<<n<<": "<<L[n].size()<<endl;
  if(L[n].size()!=(n==14?75345:n==15?270711:1003690))exit(2);}
}}
'''
eight=r'''
using D=array<U,16>;
int maskv[56],id[256],trans[64][56]; U ok[2][56]{},rep[64]{};
void init(){
 int k=0;for(int x=0;x<256;x++)if(pc(x)==3){id[x]=k;maskv[k++]=x;}
 for(int j=0;j<56;j++)for(int i=0;i<56;i++){
  int s=pc(maskv[i]&maskv[j]);if(s==0)ok[0][j]|=U(1)<<i;if(s==1||s==2)ok[1][j]|=U(1)<<i;
 }
 vector<vector<int>> states{{7,56,192}};map<vector<int>,int> reg{{states[0],0}};
 for(int s=0;s<(int)states.size();s++)for(int j=0;j<56;j++){
  bool canonical=true;vector<int> f;
  for(int group:states[s]){
   int take=group&maskv[j],omit=group^take;
   if(omit&&(omit&-omit)<take)canonical=false;
   if(take)f.push_back(take);if(omit)f.push_back(omit);
  }
  if(!canonical)continue;
  sort(f.begin(),f.end());auto [it,newstate]=reg.emplace(f,states.size());
  if(newstate)states.push_back(f);
  if(states.size()>64)abort();
  rep[s]|=U(1)<<j;trans[s][j]=it->second;
 }
}
int budget,rankv[16];M adj[16],pairv[16];unsigned char cert[16];
bool dfs(const D&d,M remaining,int state){
 if(!remaining)return true;if(--budget<0)return false;
 int u=-1,best=999999;U opts=0;
 for(M a=remaining;a;a&=a-1){int v=ix(a);U choices=d[v]&rep[state];if(!choices)return false;
  int score=128*__builtin_popcountll(choices)-rankv[v];
  if(score<best){best=score;u=v;opts=choices;}}
 M rest=remaining^bt(u),e=rest&adj[u],p=rest&pairv[u];
 while(opts&&budget>=0){int j=__builtin_ctzll(opts);opts&=opts-1;D f=d;bool good=true;
  for(M a=e;a;a&=a-1)if(!(f[ix(a)]&=ok[0][j])){good=false;break;}if(!good)continue;
  for(M a=p;a;a&=a-1)if(!(f[ix(a)]&=ok[1][j])){good=false;break;}
  if(good&&dfs(f,rest,trans[state][j])){cert[u]=maskv[j];return true;}}
 return false;
}
bool solve(const G&g,int lim){
 M ports=0,all=bt(n)-1;for(int i=0;i<n;i++){adj[i]=g[i];if(pc(adj[i])<3)ports|=bt(i);}
 for(int i=0;i<n;i++){pairv[i]=(ports&bt(i))?ports&~(bt(i)|adj[i]):0;rankv[i]=pc(pairv[i])+5*pc(adj[i]);}
 int best=-1,u=0,v=0;
 for(int i=0;i<n;i++)for(M z=adj[i]&(bt(i)-1);z;z&=z-1){
  int j=ix(z),score=rankv[i]+rankv[j];if(score>best){best=score;u=i;v=j;}}
 D d;d.fill((U(1)<<56)-1);
 for(int i=0;i<n;i++)for(int a:{u,v}){int j=a==u?id[7]:id[56];
  if(adj[a]&bt(i))d[i]&=ok[0][j];else if(pairv[a]&bt(i))d[i]&=ok[1][j];}
 cert[u]=7;cert[v]=56;budget=lim;
 if(!dfs(d,all^bt(u)^bt(v),0))return false;
 for(int i=0;i<n;i++){if(pc(cert[i])!=3)abort();for(int j=0;j<i;j++){
  int s=pc(cert[i]&cert[j]);
  if((adj[i]&bt(j))?s!=0:((ports&bt(i))&&(ports&bt(j))&&(s<1||s>2)))abort();}}
 return true;
}
'''
main=r'''
int main(){
 auto start=chrono::steady_clock::now();generate(16);init();
 auto elapsed=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
 cerr<<"generation seconds "<<elapsed()<<endl;
 for(n=15;n<=16;n++){
  string tag=to_string(n);ofstream miss("miss"+tag,ios::binary),pass("pass"+tag,ios::binary);
  int done=0,fail=0,h[17][2]{};
  for(auto&g:L[n]){
   bool yes=solve(g,350);h[pc(prof(g,n).first)][yes]++;
   if(yes)pass.write((char*)cert,n);else{miss.write((char*)g.data(),32);fail++;}
   if(++done%8192==0&&elapsed()>250)break;
  }
  if(!pass||!miss)abort();
  cout<<"order "<<n<<" tested "<<done<<" eight "<<done-fail<<" misses "<<fail<<"; ports: (pass,miss)";
  for(int i=0;i<=n;i++)cout<<" "<<h[i][1]<<","<<h[i][0];cout<<" seconds "<<elapsed()<<endl;
 }
}
'''
# Persist the *source* across reset sandboxes in stdout, without depending on external files.
for tag,s in [('GEN',gen),('EIGHT',eight)]:
    print(tag,base64.b85encode(zlib.compress(s.encode(),9)).decode(),flush=True)
(w/"run.cpp").write_text(gen+eight+main)
subprocess.run(["c++","-std=c++17","-O3","-march=native","run.cpp","-o","run"],cwd=w,check=True)
subprocess.run(["./run"],cwd=w,check=True)
from fractions import Fraction
from math import lcm
from scipy.optimize import linprog
from itertools import combinations
def law(a):
    n=len(a)
    inds=[0]
    for v in range(n):
        inds += [s|(1<<v) for s in inds if not (a[v]&s)]
    S=np.asarray(inds,dtype=np.int32)
    X=((S[None,:]>>np.arange(n)[:,None])&1).astype(np.int8)
    pairs=[(u,v) for u,v in combinations(range(n),2) if
           max(a[u].bit_count(),a[v].bit_count())<3 and not (a[u]>>v&1)]
    E=np.vstack((np.ones((1,len(S)),dtype=np.int8),X))
    P=np.array([X[u]*X[v] for u,v in pairs],dtype=np.int8).reshape(len(pairs),-1) if pairs else None
    K=np.vstack((P,-P)) if pairs else None
    sol=linprog(np.zeros(len(S)),A_eq=E,b_eq=[8]+[3]*n,A_ub=K,
                b_ub=([2]*len(pairs)+[-1]*len(pairs)) if pairs else None,method="highs-ds")
    if not sol.success: return "LP-status-"+str(sol.status),None
    J=np.flatnonzero(sol.x>1e-10)
    for bound in (10000,10000000):
        z=[Fraction(float(sol.x[j])).limit_denominator(bound) for j in J]
        d=lcm(*(x.denominator for x in z))
        c=[(inds[j],int(x*d)) for j,x in zip(J,z) if x]
        def m(s):return sum(w for t,w in c if t&s==s)
        if all(w>0 for _,w in c) and m(0)==8*d and all(m(1<<v)==3*d for v in range(n)) and all(
            d<=m((1<<u)|(1<<v))<=2*d for u,v in pairs):
            return "exact",(8*d,c)
    return "unreconstructed",None
rng=np.random.default_rng(413)
for n in (15,16):
    f=w/f"pass{n}"
    if f.exists():
        print(n,"eight stream sha256",hashlib.sha256(f.read_bytes()).hexdigest())
    f=w/f"miss{n}"
    if not f.exists() or not f.stat().st_size: continue
    a=np.fromfile(f,dtype="=u2").reshape(-1,16)[:,:n]
    p=np.array([x.bit_count() for x in range(65536)],dtype=np.uint8)[a]
    ports=(p<3).sum(1)
    # Include the most constrained dense misses, and stratify the rest by ports.
    order=[]
    for j in range(20):
        for k in sorted(set(ports)):
            idx=np.flatnonzero(ports==k)
            if j<len(idx):order.append(int(idx[(j*104729)%len(idx)]))
    counts=Counter()
    for i in dict.fromkeys(order):
        if time.monotonic()-start>282:break
        g=list(map(int,a[i]))
        status,c=law(g);counts[status]+=1
        if status!="exact":
            print("REVISIT",n,i,g,status,flush=True)
        elif counts[status]==1:
            print("Rational witness",n,"adjacency masks",g,"(denominator, mask-mass list)",c)
    print("Stratified misses",n,counts)
print("Seconds:",round(time.monotonic()-start,1))
```
