```python
import itertools, subprocess, tempfile, time, zlib, base64, shutil
from pathlib import Path
import sympy as sp

cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
using V=vector<int>;
using F=vector<U>;
int dbl[1<<18],pr[1<<18],topbit[1<<18];
void init(){
 for(int x=1;x<(1<<18);x++){
  int l=x&0x15555,h=(x>>1)&0x15555;
  dbl[x]=h|((l^h)<<1);
  int j=topbit[x]=(31-__builtin_clz(x))/2,c=x>>(2*j);
  pr[x]=c==1?x:c==2?(x^dbl[x]):dbl[x];
 }
}
int mul(int a,int v){return a==0?0:a==1?v:a==2?dbl[v]:v^dbl[v];}
struct KeyHash{
 size_t operator()(V const&v)const{
  U h=v.size()+135;for(int x:v)h=(h^(unsigned)x)*11995408973635179863ULL;return h^(h>>31);
 }
};
int stdize(V const&p,V &e){
 int a[9][4]={},b[9][4]={},k=0;
 for(int x:p){
  int y=0;
  while(x){
   int j=topbit[x],c=x>>(2*j);
   if(a[j][1]){x^=a[j][c];y^=b[j][c];}
   else{
    int v=pr[x],w=mul(c==1?1:5-c,y^(1<<(2*k)));
    a[j][1]=v;a[j][2]=dbl[v];a[j][3]=v^dbl[v];
    b[j][1]=w;b[j][2]=dbl[w];b[j][3]=w^dbl[w];
    ++k;break;
   }
  }
  if(!x){assert(y);e.push_back(pr[y]);}
 }
 sort(e.begin(),e.end());return k;
}
map<F,int> interned;
vector<F> fs;
int intern(F f){
 auto it=interned.find(f);
 if(it!=interned.end())return it->second;
 int id=fs.size();interned.emplace(f,id);fs.push_back(move(f));return id;
}
int binom(int n,int j){
 if(j>n)return 0;
 int a=1;for(int i=1;i<=j;i++)a=a*(n-i+1)/i;return a;
}
int unif(int k,int m){
 static map<pair<int,int>,int> memo;
 auto key=make_pair(k,m);auto hit=memo.find(key);if(hit!=memo.end())return hit->second;
 F f(1<<max(0,k-1),1);
 for(int s=1;s<(int)f.size();s++){int j=0;for(int i=1;i<k;i++)if(s>>(i-1)&1){f[s]*=binom(m-j,i-j);j=i;}}
 return memo[key]=intern(move(f));
}
struct Path{int m,u,v;};
vector<Path> paths[10][10];
void walk(int a,int b,int i,int j,int m,int u,int v,vector<Path>&out){
 out.push_back({m,u,v});
 for(int x=i;x<=a;x++)for(int y=j;y<=b;y++)
 if((x!=i||y!=j)&&(x!=a||y!=b))
 walk(a,b,x,y,m|(1<<(x+y-1)),u|(x>0&&x<a?1<<(x-1):0),v|(y>0&&y<b?1<<(y-1):0),out);
}
int prodflags(int a,int b,int u,int v){
 static map<array<int,4>,int> memo;
 array<int,4> key={a,b,u,v};auto hit=memo.find(key);if(hit!=memo.end())return hit->second;
 auto &p=paths[a][b];if(p.empty())walk(a,b,0,0,0,0,0,p);
 F f(1<<(a+b-1));
 for(auto t:p)f[t.m]+=fs[u][t.u]*fs[v][t.v];
 return memo[key]=intern(move(f));
}
struct Mask{U a=0,b=0;bool operator==(Mask const&o)const{return a==o.a&&b==o.b;}};
struct MH{size_t operator()(Mask x)const{return x.a*11995408973635179863ULL^(x.b*11400714819323198485ULL);}};
Mask xo(Mask x,Mask y){return{x.a^y.a,x.b^y.b};}
struct Word{Mask l,h;};
Word add(Word x,Word y){return{xo(x.l,y.l),xo(x.h,y.h)};}
unordered_map<V,int,KeyHash> memo[10];
int flags(int k,V const&e){
 int m=k+e.size();
 if(e.empty()||k<=2)return unif(k,m);
 auto it=memo[k].find(e);if(it!=memo[k].end())return it->second;
 int bit[9];for(int i=0;i<k;i++)bit[i]=1<<i;
 for(int x:e){
  int s=0;for(int j=0;j<k;j++)if((x>>(2*j))&3)s|=bit[j];
  for(int j=0;j<k;j++)if(s>>j&1)bit[j]=s;
 }
 int id;
 if(bit[0]!=(1<<k)-1){
  int t[2],f[2];
  for(int h=0;h<2;h++){
   int s=h?(((1<<k)-1)^bit[0]):bit[0];t[h]=__builtin_popcount(s);
   V ee;for(int x:e){int w=0,i=0;for(int j=0;j<k;j++)if(s>>j&1){w|=((x>>(2*j))&3)<<(2*i);++i;}if(w)ee.push_back(w);}
   sort(ee.begin(),ee.end());f[h]=flags(t[h],ee);
  }
  id=prodflags(t[0],t[1],f[0],f[1]);
 }else if(e.size()==1)id=unif(k,m);
 else{
  V p;for(int j=0;j<k;j++)p.push_back(1<<(2*j));p.insert(p.end(),e.begin(),e.end());
  assert(m<=128);
  Mask all={m>=64?~U(0):(U(1)<<m)-1,m<=64?0:m==128?~U(0):(U(1)<<(m-64))-1};
  vector<Word> words(1<<(2*(k-1)));unordered_map<Mask,int,MH> hist;
  for(int j=0;j<k;j++){
   Word c{};
   for(int i=0;i<m;i++){
    int z=(p[i]>>(2*j))&3;U b=U(1)<<(i%64);
    if(z&1)(i<64?c.l.a:c.l.b)|=b;
    if(z&2)(i<64?c.h.a:c.h.b)|=b;
   }
   Word d={c.h,xo(c.l,c.h)},cd=add(c,d);
   int n=1<<(2*j);
   for(int i=0;i<n;i++){
    Word w=add(words[i],c);
    Mask tr={all.a&~(w.l.a|w.h.a),all.b&~(w.l.b|w.h.b)};
    if(tr.a||tr.b)++hist[tr];
    if(j+1<k){words[n+i]=w;words[2*n+i]=add(words[i],d);words[3*n+i]=add(words[i],cd);}
   }
  }
  map<pair<int,int>,int> groups;
  V sel,ee;
  for(auto const&entry:hist){
   auto tr=entry.first;
   int size=__builtin_popcountll(tr.a)+__builtin_popcountll(tr.b);
   int t,child;
   if(size<=2){t=size;child=unif(t,t);}
   else{
    sel.clear();ee.clear();
    for(U x=tr.a;x;x&=x-1)sel.push_back(p[__builtin_ctzll(x)]);
    for(U x=tr.b;x;x&=x-1)sel.push_back(p[64+__builtin_ctzll(x)]);
    t=stdize(sel,ee);assert(t<k);child=flags(t,ee);
   }
   groups[{t,child}]+=entry.second;
  }
  F f(1<<(k-1));
  for(auto &g:groups){
   int t=g.first.first,child=g.first.second;auto &v=fs[child];U w=g.second;
   for(int i=0;i<(int)v.size();i++){f[i]+=w*v[i];f[(1<<(t-1))|i]+=w*v[i];}
  }
  f[0]=1;
  for(int s=1;s<(int)f.size();s++){int j=32-__builtin_clz(s),d=((1<<(2*(k-j)))-1)/3;assert(f[s]%d==0);f[s]/=d;}
  id=intern(move(f));
 }
 if(memo[k].size()<180000)memo[k].emplace(e,id);
 return id;
}
int main(){
 init();int m;
 while(cin>>m){
  V p(m),e;for(int &x:p)cin>>x;int k=stdize(p,e),id=flags(k,e);
  cout<<k;for(U x:fs[id])cout<<" "<<x;cout<<endl;
 }
}
'''
driver = r'''
from itertools import product
import sympy as sp
def profiles(n):
 ans=set()
 for e in product(range(n-5),repeat=6):
  if sum(e)!=n-6:continue
  p=tuple(sorted((1+e[i],1+e[i+3]) for i in range(3)))
  ans.add(min(p,tuple(sorted((b,a) for a,b in p))))
 return sorted(ans)
def cols(p):
 A=[i for i,(a,b) in enumerate(p) for _ in range(a)]
 B=[i for i,(a,b) in enumerate(p) for _ in range(b)]
 edge=[(i,len(A)+j) for i,a in enumerate(A) for j,b in enumerate(B) if a!=b]
 O,E=[],[];counts=[0]*4
 for tail in product((1,2,3),repeat=len(A)+len(B)-1):
  v=(1,)+tail
  if any(v[i]==v[j] for i,j in edge):continue
  s=len(set(v[:len(A)])&set(v[len(A):]));counts[s]+=1
  (E if s==3 else O).append(sum(c<<(2*i) for i,c in enumerate(v)))
 assert counts==[2**len(A)+2**len(B)-2,2*sum((2**a-1)*(2**b-1) for a,b in p),0,2]
 return O,E
y=sp.Symbol("y")
def analyze(f,r):
 h=f[:1<<(r-1)]
 for i in range(r-1):
  for m in range(len(h)):
   if m>>i&1:h[m]-=h[m^(1<<i)]
 assert min(h)>=0
 g=[0]*((r-1)//2+1)
 for s in range(1<<(r-2)):
  if not s&(s<<1):g[s.bit_count()]+=h[(len(h)-1)^s]
 q=sp.Poly.from_list(g,y,domain=sp.QQ);sf=q.sqf_part();z=0
 while q.eval(0)==0:q=q.exquo(sp.Poly(y,y,domain=sp.QQ));z+=1
 if z:sf=sf.exquo(sp.Poly(y,y,domain=sp.QQ))
 seq=sf.sturm()
 def var(t):
  v=[sp.sign(p.LC())*(-1)**p.degree() if t==-sp.oo else sp.sign(p.LC()) if t==sp.oo else sp.sign(p.eval(t)) for p in seq]
  v=[x for x in v if x];return sum(a!=b for a,b in zip(v,v[1:]))
 V=tuple(var(t) for t in (-sp.oo,0,sp.oo))
 cuts={7:(-5,-1),8:(-9,-2),9:(-20,-3,-sp.Rational(1,2))}[r]
 return g,V,z,bool(V[0]-V[1]==sf.degree()),tuple(int(sp.sign(q.eval(t))) for t in cuts)
'''
exec(driver)
print("reusable sources", base64.b85encode(zlib.compress(cpp.encode(),9)).decode(),
      base64.b85encode(zlib.compress(driver.encode(),9)).decode(), flush=True)
with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    (path/"f.cpp").write_text(cpp)
    subprocess.run([shutil.which("g++") or "c++","-O3","-std=c++17",str(path/"f.cpp"),"-o",str(path/"f")],check=True)
    for n in (7,8):
        for p in profiles(n):
            ordinary,exc=cols(p)
            t=time.monotonic()
            with subprocess.Popen([str(path/"f")],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) as proc:
                for s in range(3):
                    pts=ordinary+exc[:s]
                    proc.stdin.write(" ".join(map(str,[len(pts),*pts]))+"\n");proc.stdin.flush()
                    k,*f=map(int,proc.stdout.readline().split())
                    assert k==n and f[1]==len(pts) and len(f)==1<<(n-1)
                    if n==7 and s==0:assert analyze(f,7)[0]==[101228,3199611,8541793,1558887]
                    print(n,p,s,"results",[analyze(f,r) for r in range(7,n+1)],"sec",round(time.monotonic()-t,2),flush=True)
                proc.stdin.close()
```
