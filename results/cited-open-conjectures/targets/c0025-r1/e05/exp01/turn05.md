```python
from itertools import product, combinations
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

# Refine the remaining 2-element classes exactly. B=U is a Sylow
# 2-subgroup. Use U-conjugacy and the fixed chambers of the F4 building.
def neg(x): return tuple(-a for a in x)
def add(x,y,k=1): return tuple(a+k*b for a,b in zip(x,y))
e=[tuple(2*int(i==j) for j in range(4)) for i in range(4)]
axes=[v for u in e for v in (u,neg(u))]
short=axes+[v for u in product((-1,1),repeat=4) if u[0]==1 for v in (u,neg(u))]
idx={v:i for i,v in enumerate(short)}
rr=sorted(set(short)|{add(x,y) for x,y in combinations(axes,2) if x!=neg(y)})
roots=set(rr)
I=[1<<i for i in range(26)]
def cor(r):
    return I[24] if r in axes else I[25]^(I[24] if r.count(-1)%2 else 0)
def gen(r):
    m=I.copy()
    for j,s in enumerate(short):
        if s==neg(r): m[j]^=cor(r)^I[idx[r]]
        else:
            p=0
            while add(s,r,-p-1) in roots: p+=1
            k=1
            while (t:=add(s,r,k)) in roots:
                if comb(p+k,k)%2: m[j]^=I[idx[t]]
                k+=1
    for j,n in ((24,r[0]),(25,sum(r)//2)):
        if n%2: m[j]^=I[idx[r]]
    return m
weights=short+[(0,)*4]*2
perm=sorted(range(26), key=lambda i:weights[i], reverse=True)
def triangular_basis(m):
    return [sum(((m[j]>>a)&1)<<i for i,a in enumerate(perm)) for j in perm]
def graph(r):
    a,b,c,d=r
    v=(a+b,a-b,c+d,c-d)
    return v if r in short else tuple(i//2 for i in v)
simple=[add(e[1],e[2],-1), add(e[2],e[3],-1), e[3], (1,-1,-1,-1)]
def reflect(r,s):
    t,rem=divmod(2*sum(a*b for a,b in zip(r,s)),sum(a*a for a in s))
    assert rem==0
    return add(r,s,-t)
sp=[[rr.index(reflect(r,s)) for r in rr] for s in simple]
W=[tuple(range(48))]; wi={W[0]:0}; tree=[]
for j,w in enumerate(W):
    for i,p in enumerate(sp):
        v=tuple(w[k] for k in p)
        if v not in wi:
            wi[v]=len(W); W.append(v); tree.append([j,i])
assert len(W)==1152
def arr(v): return "{"+",".join(arr(a) if isinstance(a,list) else str(a) for a in v)+"}"
header=""
for typ,name,v in [
    ("unsigned","roots[48][26]",[triangular_basis(gen(r)) for r in rr]),
    ("int","outer[48]",[rr.index(graph(r)) for r in rr]),
    ("int","sim[4]",[rr.index(r) for r in simple]),
    ("int","op[4]",[rr.index(neg(r)) for r in simple]),
    ("int","edges[1151][2]",tree)]:
    header+=typ+" "+name+"="+arr(v)+";\n"
header+="const unsigned seed=1u<<"+str(perm.index(24))+";\n"

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <random>
#include <string>
#include <unordered_map>
#include <vector>
#include "data.h"
using namespace std;
using U=uint32_t;using L=uint64_t;using M=array<U,26>;
const L G=3311126603366400ULL, D=1575353238220800ULL, massGraph=656997251040000ULL;
const L goal=D-massGraph-2*(G/28)-3*(G/48)-G/13;
const U B=1u<<24;
M id,root[48],ref[4];vector<M> gens;
vector<pair<int,int>> child[1152];
int lo(U x){return __builtin_ctz(x);}
int hi(U x){return 31-__builtin_clz(x);}
U act(const M&m,U x){U z=0;while(x){z^=m[lo(x)];x&=x-1;}return z;}
M mul(const M&a,const M&b){M c;for(int i=0;i<26;i++)c[i]=act(a,b[i]);return c;}
M power(M a,int k){M b=id;while(k){if(k&1)b=mul(a,b);k>>=1;if(k)a=mul(a,a);}return b;}
bool upper(const M&m){for(int i=0;i<26;i++)if(m[i]>>i!=1)return false;return true;}
M inverse(const M&m){M a;for(int i=0;i<26;i++)a[i]=id[i]^act(a,m[i]^id[i]);return a;}
M conj(const M&m,const M&x,const M&mi){return mul(mi,mul(x,m));}
struct Hash{size_t operator()(const M&x)const{L h=1469598103934665603ULL;
 for(U a:x){h^=a;h*=1099511628211ULL;}return h^(h>>32);}};
int leading(const M&a,const M&b){
 for(int i=0;i<26;i++)if(U x=a[i]^b[i])return 26*i+25-hi(x);return 676;}
struct Reduced{
 array<int,676> ix{};vector<M>s;
 void add(M a){for(;;){int j=leading(a,id);if(j==676)return;
 if(!ix[j]){s.push_back(a);ix[j]=s.size();assert(s.size()<=24);return;}
 a=mul(s[ix[j]-1],a);}}
};
// In column order, high bit first, U acts trivially on each successive
// one-bit quotient of the strictly upper triangular matrices. Minimize
// x, replacing its prefix stabilizer by an index-two Schreier kernel.
pair<M,U> canon(M x){
 assert(upper(x));vector<M>s=gens;U c=B;
 while(!s.empty()){
 int first=676,p=-1;vector<int>d;M next;
 for(int i=0;i<(int)s.size();i++){
 M v=conj(s[i],x,inverse(s[i]));int j=leading(x,v);d.push_back(j);
 if(j<first){first=j;p=i;next=v;}}
 if(p<0)break;
 M t=s[p],ti=inverse(t);if((x[first/26]>>(25-first%26))&1)x=next;
 Reduced k;
 for(int i=0;i<(int)s.size();i++){const M&a=s[i];
 if(d[i]==first){k.add(mul(a,ti));k.add(mul(t,a));}
 else{k.add(a);k.add(conj(ti,a,t));}}
 s.swap(k.s);c/=2;assert(c);
 }return {x,c};
}
vector<U> om;
struct Tab{U t[4][256]{};Tab(const M&m){for(int j=0;j<4;j++)for(U i=1;i<256;i++){
 int k=8*j+lo(i);t[j][i]=t[j][i&(i-1)]^(k<26?m[k]:0);}}
 U operator()(U x)const{return t[0][x&255]^t[1][x>>8&255]^t[2][x>>16&255]^t[3][x>>24];}};
bool hit(const M&m){Tab t(m);for(U x:om)if(t(x)==x)return true;return false;}
void init(){
 for(int i=0;i<26;i++)id[i]=1<<i;
 for(int i=0;i<48;i++){copy(roots[i],roots[i]+26,root[i].begin());assert(upper(root[i])==(i>=24));}
 for(int i=24;i<48;i++)gens.push_back(root[i]);
 for(int j=0;j<4;j++)ref[j]=mul(root[sim[j]],mul(root[op[j]],root[sim[j]]));
 for(int i=0;i<1151;i++)child[edges[i][0]].emplace_back(edges[i][1],i+1);
 vector<unsigned char> seen(1u<<26);om.push_back(seed);seen[seed]=1;
 for(size_t i=0;i<om.size();i++)for(int j=0;j<4;j++)for(int k:{sim[j],op[j]}){
 U v=act(root[k],om[i]);if(!seen[v]){seen[v]=1;om.push_back(v);}}
 assert(om.size()==69888);
}
using Trans=array<array<int,2>,4>;
unordered_map<M,int,Hash> known;
L subtotal=0;int ncl=0;
void paths(int w,const vector<L>&f,const vector<Trans>&adj,vector<L>&total){
 for(size_t i=0;i<f.size();i++)total[i]+=f[i];
 for(auto [s,v]:child[w]){
 vector<L> a(f.size());bool any=false;
 for(size_t i=0;i<f.size();i++)if(f[i]&&adj[i][s][0]>=0){
 for(int k:adj[i][s])a[k]+=f[i];any=true;}
 if(any)paths(v,a,adj,total);
 }}
void assess(const M&m,const M&n,const string&word,int exp){
 if(subtotal==goal||hit(m)||hit(n))return;
 auto [x,c]=canon(m);if(known.count(x))return;
 int order=1;for(M y=m;y!=id;y=mul(y,y))order*=2;
 vector<M> queue{x};vector<U> cu{c};vector<Trans> adj;unordered_map<M,int,Hash> ix;
 ix[x]=0;
 for(size_t i=0;i<queue.size();i++){
 Trans a;M z=queue[i];
 for(int s=0;s<4;s++){
 M v=conj(ref[s],z,ref[s]);a[s]={-1,-1};if(!upper(v))continue;
 for(int b=0;b<2;b++){
 if(b)v=conj(ref[s],conj(root[sim[s]],z,root[sim[s]]),ref[s]);
 assert(upper(v));auto [y,cy]=canon(v);
 auto [it,added]=ix.emplace(y,(int)queue.size());
 if(added){assert(!known.count(y));queue.push_back(y);cu.push_back(cy);}
 else assert(cu[it->second]==cy);a[s][b]=it->second;
 }}adj.push_back(a);}
 vector<L> f(queue.size()),total(queue.size());f[0]=1;paths(0,f,adj,total);
 L cent=total[0]*cu[0];assert(cent&&G%cent==0);
 for(size_t i=0;i<queue.size();i++){
 assert(total[i]*cu[i]==cent);known[queue[i]]=ncl+1;}
 subtotal+=G/cent;
 cout<<"EXACT "<<++ncl<<" order "<<order<<" centralizer "<<cent<<" size "<<G/cent
 <<" word "<<word<<" power "<<exp<<" U-classes "<<queue.size()
 <<" first-mark "<<total[0]<<" first-CU "<<cu[0]<<" remaining "<<(long long)goal-(long long)subtotal<<endl;
 assert(subtotal<=goal);
}
void wordtest(string w,bool allpowers){
 M m=id,n=id;string g;for(char ch:w){int j=ch-'A';m=mul(m,root[j]);n=mul(n,root[outer[j]]);g+=char('A'+outer[j]);}
 assert(upper(m)&&upper(n));
 int o=1;for(M y=m;y!=id;y=mul(y,y))o*=2;
 for(int k=1;k<o&&subtotal!=goal;k++)if(allpowers||o%k==0){
 M x=power(m,k),y=power(n,k);assess(x,y,w,k);assess(y,x,g,k);}
}
int main(){init();string w;
 while(cin>>w)wordtest(w,true);
 mt19937 rng(20261202);
 for(int i=0;i<30000&&subtotal!=goal;i++){
 string s;int p=1+rng()%7;for(int j=24;j<48;j++)if((int)(rng()%8)<p)s+=char('A'+j);
 wordtest(s,false);}
 cout<<"FINAL 2-part missed by both embeddings "<<subtotal<<" target "<<goal
 <<" residual "<<goal-subtotal<<endl;
}
'''
seeds=r"""\]^abdegilo
YZ[_cehjklop
YZ[\]^_`abcdefhjkln
YZ[\]`abcdeijkmnop
YZ\^_`adegkno
YZ\]^_`abdfhiklnp
[^_adefijklnop
YZ\]^`bcdefhijklmnop"""
with TemporaryDirectory(prefix="f4-flags-") as d:
    p=Path(d)
    (p/"data.h").write_text(header)
    (p/"main.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","-march=native",
                    "main.cpp","-o","flags"],check=True,cwd=p)
    try:
        run=subprocess.run(["./flags"],cwd=p,input=seeds,text=True,capture_output=True,timeout=265)
        print(run.stdout,run.stderr,"exit",run.returncode)
    except subprocess.TimeoutExpired as ex:
        print((ex.stdout or b"").decode(),"Time limit; only completed EXACT rows are counted.")
```
