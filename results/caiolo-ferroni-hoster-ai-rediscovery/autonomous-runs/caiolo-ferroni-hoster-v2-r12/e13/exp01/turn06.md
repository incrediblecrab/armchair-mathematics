```python
import itertools, math, shutil, subprocess, tempfile, time
from pathlib import Path
from collections import Counter
import sympy as sp

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>
using namespace std;
using V=vector<int>;using U=uint64_t;using M=__uint128_t;using F=vector<U>;
int dbl[1<<18],norm[1<<18],piv[1<<18];
int mul(int a,int v){return !a?0:a==1?v:a==2?dbl[v]:dbl[v]^v;}
int dot(int x,int y){
 int a=x&0x15555,b=(x>>1)&0x15555,c=y&0x15555,d=(y>>1)&0x15555;
 return __builtin_parity((a&c)^(b&d))+2*__builtin_parity((a&d)^(b&c)^(b&d));
}
int pc(M a){return __builtin_popcountll((U)a)+__builtin_popcountll((U)(a>>64));}
int ix4[256];M planes[85],line[357];array<int,5> on[357];unsigned lines3[64];
void init(){
 for(int x=1;x<(1<<18);x++){
  int l=x&0x15555,h=(x>>1)&0x15555;dbl[x]=h|((l^h)<<1);
  int j=piv[x]=(31-__builtin_clz(x))/2,c=x>>(2*j);norm[x]=mul(c==1?1:5-c,x);
 }
 V ps;for(int x=1;x<256;x++)if(norm[x]==x){ix4[x]=ps.size();ps.push_back(x);}
 assert(ps.size()==85);
 for(int i=0;i<85;i++)for(int j=0;j<85;j++)if(!dot(ps[i],ps[j])){
  planes[i]|=M(1)<<j;if(i<21&&j<21)lines3[ps[j]]|=1u<<i;
 }
 int z=0;
 for(int i=0;i<85;i++)for(int j=0;j<i;j++){
  M a=planes[i]&planes[j];int first=-1,second=-1;array<int,5> b{};int t=0;
  for(int h=0;h<85;h++)if((planes[h]&a)==a){b[t++]=h;if(first<0)first=h;else if(second<0)second=h;}
  assert(t==5&&pc(a)==5);
  if(first==j&&second==i){line[z]=a;on[z++]=b;}
 }
 assert(z==357);
}
int standard(V const&p,V &e){
 int a[9][4]={},b[9][4]={},k=0;
 for(int x:p){
  int y=0;
  while(x){
   int j=piv[x],c=x>>(2*j);
   if(a[j][1]){x^=a[j][c];y^=b[j][c];}
   else{
    int v=norm[x],w=mul(c==1?1:5-c,y^(1<<(2*k)));
    a[j][1]=v;a[j][2]=dbl[v];a[j][3]=v^dbl[v];
    b[j][1]=w;b[j][2]=dbl[w];b[j][3]=w^dbl[w];++k;break;
   }
  }
  if(!x){assert(y);e.push_back(norm[y]);}
 }
 sort(e.begin(),e.end());return k;
}
map<F,int> interned;vector<const F*> ff;
int store(F f){auto t=interned.emplace(move(f),ff.size());if(t.second)ff.push_back(&t.first->first);return t.first->second;}
int unif(int k,int m){
 static int ids[10][24];assert(m<24);if(ids[k][m])return ids[k][m]-1;
 F f(1<<max(0,k-1),1);for(int s=1;s<(int)f.size();s++){
  int j=0;for(int h=1;h<k;h++)if(s>>(h-1)&1){
   int b=1;for(int i=1;i<=h-j;i++)b=b*(m-j-i+1)/i;
   f[s]*=b;j=h;
  }
 }
 int id=store(move(f));ids[k][m]=1+id;return id;
}
using Path=array<int,3>;vector<Path> paths[10][10];
void walk(int a,int b,int i,int j,int m,int u,int v,vector<Path>&out){
 out.push_back({m,u,v});for(int x=i;x<=a;x++)for(int y=j;y<=b;y++)
 if((x!=i||y!=j)&&(x!=a||y!=b))
 walk(a,b,x,y,m|(1<<(x+y-1)),u|(x>0&&x<a?1<<(x-1):0),v|(y>0&&y<b?1<<(y-1):0),out);
}
int prodflags(int a,int b,int u,int v){
 static map<array<int,4>,int> memo;array<int,4> key={a,b,u,v};
 auto hit=memo.find(key);if(hit!=memo.end())return hit->second;
 auto &p=paths[a][b];if(p.empty())walk(a,b,0,0,0,0,0,p);
 F f(1<<(a+b-1));for(auto [m,x,y]:p)f[m]+=(*ff[u])[x]*(*ff[v])[y];
 return memo[key]=store(move(f));
}
struct VH{size_t operator()(V const&v)const{
 U h=v.size()+135;for(int x:v)h=(h^(unsigned)x)*11995408973635179863ULL;return h^(h>>31);
}};
struct MH{size_t operator()(M x)const{return (U)x*11995408973635179863ULL^(U)(x>>64)*11400714819323198485ULL;}};
struct Word{M a,b;};Word operator^(Word x,Word y){return{x.a^y.a,x.b^y.b};}
unordered_map<V,int,VH> memo[10],dualMemo[10][4];
int flags(int k,V const&e){
 int m=k+e.size();if(e.empty()||k<=2)return unif(k,m);
 auto it=memo[k].find(e);if(it!=memo[k].end())return it->second;
 int id;
 if(k==3){
  unsigned once=0,twice=0;auto upd=[&](int x){twice|=once&lines3[x];once|=lines3[x];};
  upd(1);upd(4);upd(16);for(int x:e)upd(x);
  id=store({1,(U)m,(U)__builtin_popcount(twice),(U)(5*m-__builtin_popcount(once^twice))});
 }else if(k==4){
  M pts=0;for(int j=0;j<4;j++)pts|=M(1)<<ix4[1<<(2*j)];
  for(int x:e)pts|=M(1)<<ix4[x];assert(pc(pts)==m);
  int nl[85]={},ni[85]={};F f(8);f[0]=1;f[1]=m;
  for(int l=0;l<357;l++){int t=pc(pts&line[l]);if(t<2)continue;
   f[2]++;f[3]+=t;for(int h:on[l]){nl[h]++;ni[h]+=t;}
  }
  for(int h=0;h<85;h++)if(nl[h]>1){f[4]++;f[5]+=pc(planes[h]&pts);f[6]+=nl[h];f[7]+=ni[h];}
  id=store(move(f));
 }else{
  int bit[9];for(int i=0;i<k;i++)bit[i]=1<<i;
  for(int x:e){int s=0;for(int j=0;j<k;j++)if((x>>(2*j))&3)s|=bit[j];for(int j=0;j<k;j++)if(s>>j&1)bit[j]=s;}
  if(bit[0]!=(1<<k)-1){
   int t[2],f[2];for(int h=0;h<2;h++){
    int s=h?(((1<<k)-1)^bit[0]):bit[0];t[h]=__builtin_popcount(s);V ee;
    for(int x:e){int w=0,i=0;for(int j=0;j<k;j++)if(s>>j&1){w|=((x>>(2*j))&3)<<(2*i);++i;}if(w)ee.push_back(w);}
    sort(ee.begin(),ee.end());f[h]=flags(t[h],ee);
   }
   id=prodflags(t[0],t[1],f[0],f[1]);
  }else if(e.size()==1)id=unif(k,m);
  else{
   V dk;int c=e.size();
   if(c<=3){
    for(int j=0;j<k;j++){int w=0;for(int i=0;i<c;i++)w|=((e[i]>>(2*j))&3)<<(2*i);assert(w);dk.push_back(norm[w]);}
    for(int i=0;i<c;i++)dk.push_back(1<<(2*i));
    if(c==2){array<int,16> counts{};for(int z:dk)counts[z]++;dk.clear();for(int z:counts)if(z)dk.push_back(z);}
    sort(dk.begin(),dk.end());auto &tab=dualMemo[k][c];auto hit=tab.find(dk);
    if(hit!=tab.end()){id=hit->second;if(memo[k].size()<180000)memo[k].emplace(e,id);return id;}
   }
   V p;for(int j=0;j<k;j++)p.push_back(1<<(2*j));p.insert(p.end(),e.begin(),e.end());
   assert(m<128);M full=(M(1)<<m)-1;
   vector<Word> words(1<<(2*(k-1)));unordered_map<M,int,MH> hist;
   for(int j=0;j<k;j++){
    Word a{};for(int i=0;i<m;i++){int z=(p[i]>>(2*j))&3;if(z&1)a.a|=M(1)<<i;if(z&2)a.b|=M(1)<<i;}
    Word b={a.b,a.a^a.b},ab=a^b;int n=1<<(2*j);
    for(int i=0;i<n;i++){
     auto w=words[i]^a;M tr=full&~(w.a|w.b);if(tr)++hist[tr];
     if(j+1<k){words[n+i]=w;words[2*n+i]=words[i]^b;words[3*n+i]=words[i]^ab;}
    }
   }
   map<pair<int,int>,int> groups;V sel,ee;
   for(auto const&[tr,w]:hist){
    U a=tr,b=tr>>64;int t=pc(tr),child;
    if(t<=2)child=unif(t,t);else{
     sel.clear();ee.clear();
     for(;a;a&=a-1)sel.push_back(p[__builtin_ctzll(a)]);
     for(;b;b&=b-1)sel.push_back(p[64+__builtin_ctzll(b)]);
     t=standard(sel,ee);assert(t<k);child=flags(t,ee);
    }
    groups[{t,child}]+=w;
   }
   F f(1<<(k-1));for(auto &[key,w]:groups){auto [t,ch]=key;auto &v=*ff[ch];
    for(int i=0;i<(int)v.size();i++){U z=v[i]*w;f[i]+=z;f[(1<<(t-1))|i]+=z;}
   }
   f[0]=1;for(int s=1;s<(int)f.size();s++){int j=32-__builtin_clz(s),d=((1<<(2*(k-j)))-1)/3;assert(f[s]%d==0);f[s]/=d;}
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
  int id=-1,t=0;for(int s=0;s<3;s++){
   if(!s||!dot(p[m-3+s],h)){if(s)sel.push_back(p[m-3+s]);V e;t=standard(sel,e);assert(t<n);if(t)id=flags(t,e);}
   if(t){auto &f=*ff[id];for(int j=0;j<(int)f.size();j++){U v=f[j]*w;acc[s][j]+=v;acc[s][j|(1<<(t-1))]+=v;}}
  }
 }
 for(auto &f:acc){
  f[0]=1;for(int s=1;s<(int)f.size();s++){int j=32-__builtin_clz(s),d=((1<<(2*(n-j)))-1)/3;assert(f[s]%d==0);f[s]/=d;}
  for(U x:f)cout<<x<<" ";cout<<endl;
 }
}
'''

def inputs(p):
    sizes=tuple(a for a,b in p)+tuple(b for a,b in p)
    A,B=([i for i,k in enumerate(half) for _ in range(k)] for half in (sizes[:3],sizes[3:]))
    edges=[(i,len(A)+j) for i,a in enumerate(A) for j,b in enumerate(B) if a!=b]
    def pack(v): return sum(x<<(2*i) for i,x in enumerate(v))
    O,E=[],[]
    for tail in itertools.product((1,2,3),repeat=sum(sizes)-1):
        v=(1,)+tail
        if any(v[i]==v[j] for i,j in edges): continue
        t=len(set(v[:len(A)])&set(v[len(A):]));assert t!=2
        (E if t==3 else O).append(pack(v))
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
        orb={tuple(tr[b[i]] for i in ix) for ix,tr in groups};seen.update(orb)
        h=pack(itertools.chain.from_iterable(b))
        if h:
            w=len(orb)*math.prod(sizeorbit[t] for t in b);assert w%3==0
            normals.append((h,w//3))
    assert sum(w for _,w in normals)==(4**sum(sizes)-1)//3
    return O+E,normals

def analyze(flags,r):
    f=flags[:1<<(r-1)]; h=f.copy(); d=(r-1)//2
    for i in range(r-1):
        for m in range(len(h)):
            if m>>i&1: h[m]-=h[m^(1<<i)]
    assert min(h)>=0
    g=[0]*(d+1)
    for s in range(1<<(r-2)):
        if not s&(s<<1):g[s.bit_count()]+=h[(len(h)-1)^s]
    # Expand C^{-1} Z(-x) over the actual chains; compare r exact evaluations.
    for x in range(r):
        geom=[sum(x**j for j in range(k)) for k in range(r+2)]
        total=0
        for s,count in enumerate(f):
            rho=[0]+[i for i in range(1,r) if s>>(i-1)&1]
            total+=(-1)**(r+len(rho))*count*geom[r-rho[-1]]*math.prod(geom[b-a+1] for a,b in zip(rho,rho[1:]))
        assert total==sum(v*x**i*(1+x)**(r-1-2*i) for i,v in enumerate(g))
    y=sp.Symbol("y");q=sp.Poly.from_list(g,y,domain=sp.QQ);sf=q.sqf_part()
    z=0;q1=q
    while q1.eval(0)==0:q1=q1.exquo(sp.Poly(y,y,domain=sp.QQ));z+=1
    if z:sf=sf.exquo(sp.Poly(y,y,domain=sp.QQ))
    seq=sf.sturm()
    def var(t):
        v=[sp.sign(p.LC())*(-1)**p.degree() if t==-sp.oo else sp.sign(p.LC()) if t==sp.oo else sp.sign(p.eval(t)) for p in seq]
        v=[a for a in v if a];return sum(a!=b for a,b in zip(v,v[1:]))
    V=tuple(var(t) for t in (-sp.oo,0,sp.oo))
    cuts={7:(-5,-1),8:(-9,-2),9:(-20,-3,-sp.Rational(1,2))}[r]
    return g,V,z,bool(V[0]-V[1]==sf.degree()),tuple(int(sp.sign(q.eval(t))) for t in cuts)

with tempfile.TemporaryDirectory() as td:
    path=Path(td);(path/"f.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "c++","-std=c++17","-O3","-mpopcnt",str(path/"f.cpp"),"-o",str(path/"f")],check=True)
    start=time.monotonic()
    for p in [((1,1),(1,1),(1,2)),((1,1),(1,2),(3,1)),((1,1),(1,2),(2,2))]:
        n=sum(a+b for a,b in p);pts,orb=inputs(p)
        print("profile",p,"orbits",len(orb),"columns",len(pts),flush=True)
        args=" ".join(map(str,[n,len(pts),len(orb),*pts]))+"\n"+"".join(f"{h} {w}\n" for h,w in orb)
        t=time.monotonic();limit=274-(t-start)
        if limit<10:break
        try: proc=subprocess.run([str(path/"f")],input=args,text=True,stdout=subprocess.PIPE,timeout=limit,check=True)
        except subprocess.TimeoutExpired:
            print("unfinished",p,flush=True);break
        rows=[list(map(int,l.split())) for l in proc.stdout.splitlines()];assert len(rows)==3
        for s,f in enumerate(rows):
            assert f[1]==len(pts)-2+s and len(f)==1<<(n-1)
            ans=[analyze(f,r) for r in range(7,n+1)]
            if n==7:assert ans[0][0][0]==[101228,135297,174081][s]
            print("stage",s,"results",ans,flush=True)
        print("seconds",round(time.monotonic()-t,1),flush=True)
```
