```python
import itertools, math, shutil, subprocess, tempfile, time
from collections import Counter
from pathlib import Path
import sympy as sp

engine = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>
using namespace std;
using V=vector<int>;using U=uint64_t;using F=vector<U>;using M=__uint128_t;
int db[1<<18],normed[1<<18],pivot[1<<18];
int mul(int a,int v){return a==0?0:a==1?v:a==2?db[v]:db[v]^v;}
int dot(int x,int y){
 int a=x&0x15555,b=(x>>1)&0x15555,c=y&0x15555,d=(y>>1)&0x15555;
 return __builtin_parity((a&c)^(b&d))+2*__builtin_parity((a&d)^(b&c)^(b&d));
}
unsigned lines[64];
void init(){
 for(int x=1;x<(1<<18);x++){
  int l=x&0x15555,h=(x>>1)&0x15555;db[x]=h|((l^h)<<1);
  int j=pivot[x]=(31-__builtin_clz(x))/2,c=x>>(2*j);normed[x]=mul(c==1?1:5-c,x);
 }
 int i=0;for(int y=1;y<64;y++)if(normed[y]==y){
  for(int x=1;x<64;x++)if(!dot(x,y))lines[x]|=1u<<i;
  ++i;
 }assert(i==21);
}
int standard(V const&p,V &e){
 int a[9][4]={},b[9][4]={},k=0;
 for(int x:p){
  int y=0;
  while(x){
   int j=pivot[x],c=x>>(2*j);
   if(a[j][1]){x^=a[j][c];y^=b[j][c];}
   else{
    int v=normed[x],w=mul(c==1?1:5-c,y^(1<<(2*k)));
    a[j][1]=v;a[j][2]=db[v];a[j][3]=v^db[v];
    b[j][1]=w;b[j][2]=db[w];b[j][3]=w^db[w];
    ++k;break;
   }
  }
  if(!x){assert(y);e.push_back(normed[y]);}
 }
 sort(e.begin(),e.end());return k;
}
struct VH{size_t operator()(V const&v)const{
 U h=v.size()+135;for(int x:v)h=(h^(unsigned)x)*11995408973635179863ULL;return h^(h>>31);
}};
struct MH{size_t operator()(M x)const{
 return (U)x*11995408973635179863ULL^(U)(x>>64)*11400714819323198485ULL;
}};
map<F,int> interned;vector<const F*> dataf;
int store(F f){
 auto t=interned.emplace(move(f),dataf.size());
 if(t.second)dataf.push_back(&t.first->first);
 return t.first->second;
}
int binom(int n,int j){int a=1;for(int i=1;i<=j;i++)a=a*(n-i+1)/i;return a;}
int unif(int k,int m){
 static int ids[10][24];
 if(ids[k][m])return ids[k][m]-1;
 F f(1<<max(0,k-1),1);
 for(int s=1;s<(int)f.size();s++){int j=0;for(int i=1;i<k;i++)if(s>>(i-1)&1){f[s]*=binom(m-j,i-j);j=i;}}
 int id=store(move(f));ids[k][m]=1+id;return id;
}
using Path=array<int,3>;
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
 F f(1<<(a+b-1));auto &left=*dataf[u],&right=*dataf[v];
 for(auto [m,x,y]:p)f[m]+=left[x]*right[y];
 return memo[key]=store(move(f));
}
struct Word{M a,b;};
Word operator^(Word x,Word y){return{x.a^y.a,x.b^y.b};}
unordered_map<V,int,VH> memo[10],dualMemo[10][4];
int flags(int k,V const&e){
 int m=k+e.size();
 if(e.empty()||k<=2)return unif(k,m);
 auto it=memo[k].find(e);if(it!=memo[k].end())return it->second;
 int id;
 if(k==3){
  unsigned once=0,twice=0;
  auto update=[&](int x){twice|=once&lines[x];once|=lines[x];};
  update(1);update(4);update(16);for(int x:e)update(x);
  id=store({1,(U)m,(U)__builtin_popcount(twice),(U)(5*m-__builtin_popcount(once^twice))});
 }else{
  int bit[9];for(int i=0;i<k;i++)bit[i]=1<<i;
  for(int x:e){
   int s=0;for(int j=0;j<k;j++)if((x>>(2*j))&3)s|=bit[j];
   for(int j=0;j<k;j++)if(s>>j&1)bit[j]=s;
  }
  if(bit[0]!=(1<<k)-1){
   int t[2],f[2];for(int h=0;h<2;h++){
    int s=h?(((1<<k)-1)^bit[0]):bit[0];t[h]=__builtin_popcount(s);
    V ee;for(int x:e){int w=0,i=0;for(int j=0;j<k;j++)if(s>>j&1){w|=((x>>(2*j))&3)<<(2*i);++i;}if(w)ee.push_back(w);}
    sort(ee.begin(),ee.end());f[h]=flags(t[h],ee);
   }
   id=prodflags(t[0],t[1],f[0],f[1]);
  }else if(e.size()==1)id=unif(k,m);
  else{
   V dk;int c=e.size();
   if(c<=3){
    for(int j=0;j<k;j++){int w=0;for(int i=0;i<c;i++)w|=((e[i]>>(2*j))&3)<<(2*i);dk.push_back(normed[w]);}
    for(int i=0;i<c;i++)dk.push_back(1<<(2*i));
    if(c==2){
     array<int,16> counts{};for(int z:dk)counts[z]++;dk.clear();
     for(int z:counts)if(z)dk.push_back(z);
    }
    sort(dk.begin(),dk.end());auto &tab=dualMemo[k][c];auto hit=tab.find(dk);
    if(hit!=tab.end()){id=hit->second;if(memo[k].size()<180000)memo[k].emplace(e,id);return id;}
   }
   V p;for(int j=0;j<k;j++)p.push_back(1<<(2*j));p.insert(p.end(),e.begin(),e.end());
   assert(m<128);M full=(M(1)<<m)-1;
   vector<Word> words(1<<(2*(k-1)));unordered_map<M,int,MH> hist;
   for(int j=0;j<k;j++){
    Word a{};for(int i=0;i<m;i++){int z=(p[i]>>(2*j))&3;
     if(z&1)a.a|=M(1)<<i;if(z&2)a.b|=M(1)<<i;
    }
    Word b={a.b,a.a^a.b},ab=a^b;
    int n=1<<(2*j);for(int i=0;i<n;i++){
     auto w=words[i]^a;M tr=full&~(w.a|w.b);if(tr)++hist[tr];
     if(j+1<k){words[n+i]=w;words[2*n+i]=words[i]^b;words[3*n+i]=words[i]^ab;}
    }
   }
   map<pair<int,int>,int> groups;V sel,ee;
   for(auto const&[tr,w]:hist){
    U a=tr,b=tr>>64;int t=__builtin_popcountll(a)+__builtin_popcountll(b),child;
    if(t<=2)child=unif(t,t);
    else{
     sel.clear();ee.clear();
     for(;a;a&=a-1)sel.push_back(p[__builtin_ctzll(a)]);
     for(;b;b&=b-1)sel.push_back(p[64+__builtin_ctzll(b)]);
     t=standard(sel,ee);assert(t<k);child=flags(t,ee);
    }
    groups[{t,child}]+=w;
   }
   F f(1<<(k-1));for(auto &[key,w]:groups){
    auto [t,child]=key;auto &v=*dataf[child];
    for(int i=0;i<(int)v.size();i++){U z=v[i]*w;f[i]+=z;f[(1<<(t-1))|i]+=z;}
   }
   f[0]=1;for(int s=1;s<(int)f.size();s++){
    int j=32-__builtin_clz(s),d=((1<<(2*(k-j)))-1)/3;assert(f[s]%d==0);f[s]/=d;
   }
   id=store(move(f));if(c<=3)dualMemo[k][c].emplace(move(dk),id);
  }
 }
 if(memo[k].size()<180000)memo[k].emplace(e,id);return id;
}
int main(){
 init();int n,m,N;cin>>n>>m>>N;V p(m);for(int &x:p)cin>>x;
 for(int s=0;s<3;s++){V e,q(p.begin(),p.end()-2+s);assert(standard(q,e)==n);}
 vector<F> acc(3,F(1<<(n-1)));
 for(int i=0;i<N;i++){
  int h,w;cin>>h>>w;V sel;for(int j=0;j<m-2;j++)if(!dot(p[j],h))sel.push_back(p[j]);
  int id=-1,t=0;
  for(int s=0;s<3;s++){
   if(!s||!dot(p[m-3+s],h)){
    if(s)sel.push_back(p[m-3+s]);V e;t=standard(sel,e);assert(t<n);if(t)id=flags(t,e);
   }
   if(t){auto &f=*dataf[id];for(int j=0;j<(int)f.size();j++){
    U v=f[j]*w;acc[s][j]+=v;acc[s][j|(1<<(t-1))]+=v;
   }}
  }
 }
 for(auto &f:acc){
  f[0]=1;for(int s=1;s<(int)f.size();s++){int j=32-__builtin_clz(s),d=((1<<(2*(n-j)))-1)/3;assert(f[s]%d==0);f[s]/=d;}
  for(U x:f)cout<<x<<" ";cout<<endl;
 }
}
'''
def inputs(p):
    sizes = tuple(a for a,b in p)+tuple(b for a,b in p)
    A,B = ([i for i,k in enumerate(half) for _ in range(k)]
           for half in (sizes[:3],sizes[3:]))
    edges = [(i,len(A)+j) for i,a in enumerate(A) for j,b in enumerate(B) if a!=b]
    O,E=[],[]
    def pack(v): return sum(x<<(2*i) for i,x in enumerate(v))
    for tail in itertools.product((1,2,3),repeat=sum(sizes)-1):
        v=(1,)+tail
        if any(v[i]==v[j] for i,j in edges): continue
        s=len(set(v[:len(A)])&set(v[len(A):]))
        assert s!=2
        (E if s==3 else O).append(pack(v))
    assert len(E)==2 and len(O)==2**len(A)+2**len(B)-2+2*sum((2**a-1)*(2**b-1) for a,b in p)
    choices=[list(itertools.combinations_with_replacement(range(4),k)) for k in sizes]
    blocks=set(itertools.chain.from_iterable(choices))
    sizeorbit={b: math.factorial(len(b))//math.prod(map(math.factorial,Counter(b).values())) for b in blocks}
    groups=[]
    for flip,perm in itertools.product(range(2),itertools.permutations(range(3))):
        ix=tuple(perm[i%3]+3*((i//3)^flip) for i in range(6))
        if tuple(sizes[i] for i in ix)!=sizes: continue
        odd=sum(perm[i]>perm[j] for i,j in itertools.combinations(range(3),2))%2
        for g in ((0,1,2,3),(0,2,3,1),(0,3,1,2)):
            g=tuple(g[x] for x in ((0,1,3,2) if odd else (0,1,2,3)))
            groups.append((ix,{b:tuple(sorted(g[x] for x in b)) for b in blocks}))
    seen=set(); normals=[]
    for b in itertools.product(*choices):
        if b in seen: continue
        orb={tuple(tr[b[i]] for i in ix) for ix,tr in groups}
        seen.update(orb)
        h=pack(itertools.chain.from_iterable(b))
        if h:
            w=len(orb)*math.prod(sizeorbit[t] for t in b)
            assert w%3==0
            normals.append((h,w//3))
    assert sum(w for _,w in normals)==(4**sum(sizes)-1)//3
    return O+E,normals

def analyze(f,r):
    h=f[:1<<(r-1)]
    for i in range(r-1):
        for m in range(len(h)):
            if m>>i&1: h[m]-=h[m^(1<<i)]
    assert min(h)>=0
    d=(r-1)//2; g=[0]*(d+1)
    for s in range(1<<(r-2)):
        if not s&(s<<1):g[s.bit_count()]+=h[(len(h)-1)^s]
    y=sp.Symbol("y")
    q=sp.Poly.from_list(g,y,domain=sp.QQ);sf=q.sqf_part();z=0
    while q.eval(0)==0:q=q.exquo(sp.Poly(y,y,domain=sp.QQ));z+=1
    if z:sf=sf.exquo(sp.Poly(y,y,domain=sp.QQ))
    seq=sf.sturm()
    def var(t):
        v=[sp.sign(p.LC())*(-1)**p.degree() if t==-sp.oo else sp.sign(p.LC()) if t==sp.oo else sp.sign(p.eval(t)) for p in seq]
        v=[a for a in v if a];return sum(a!=b for a,b in zip(v,v[1:]))
    V=tuple(var(t) for t in (-sp.oo,0,sp.oo))
    cuts={7:(-5,-1),8:(-9,-2),9:(-20,-3,-sp.Rational(1,2))}[r]
    return g,V,z,bool(V[0]-V[1]==sf.degree()),tuple(int(sp.sign(q.eval(t))) for t in cuts)

with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    (path/"f.cpp").write_text(engine)
    subprocess.run([shutil.which("g++") or "c++","-std=c++17","-O3",str(path/"f.cpp"),"-o",str(path/"f")],check=True)
    start=time.monotonic()
    for p in [((1,1),(1,1),(1,2)),((1,1),(1,1),(2,3)),((1,1),(1,2),(1,3)),((1,1),(1,2),(3,1)),((1,1),(1,2),(2,2))]:
        n=sum(a+b for a,b in p);pts,orb=inputs(p)
        print("profile",p,"orbits",len(orb),"columns",len(pts),flush=True)
        data=" ".join(map(str,[n,len(pts),len(orb),*pts]))+"\n"+"".join(f"{h} {w}\n" for h,w in orb)
        t=time.monotonic();limit=270-(t-start)
        if limit<10:break
        try:
            proc=subprocess.run([str(path/"f")],input=data,text=True,stdout=subprocess.PIPE,timeout=limit,check=True)
        except subprocess.TimeoutExpired:
            print("unfinished",p,flush=True);break
        rows=[list(map(int,l.split())) for l in proc.stdout.splitlines()]
        assert len(rows)==3
        for s,f in enumerate(rows):
            assert f[1]==len(pts)-2+s and len(f)==1<<(n-1)
            ans=[analyze(f,r) for r in range(7,n+1)]
            if n==7:assert ans[0][0][0]==[101228,135297,174081][s]
            print("stage",s,"results",ans,flush=True)
        print("seconds",round(time.monotonic()-t,1),flush=True)
```
