```python
from pathlib import Path
from itertools import product, combinations
from math import comb
import tempfile, shutil, subprocess

# Seek the requested individual missed classes, using the exact D from turn 1
# as a stopping certificate rather than assuming a random search is exhaustive.
work = Path(tempfile.mkdtemp(prefix="f4classes-", dir=".")).resolve()
print("Computation directory:", work, flush=True)
cc = shutil.which("g++") or shutil.which("clang++")
if cc is None:
    print("No C++ compiler for the class-by-class refinement.")
    raise SystemExit

def neg(x): return tuple(-a for a in x)
def add(x,y,k=1): return tuple(a+k*b for a,b in zip(x,y))
e = [tuple(2*int(i==j) for j in range(4)) for i in range(4)]
axes = [v for u in e for v in (u,neg(u))]
half = list(product((-1,1),repeat=4))
short = axes+[v for u in half if u[0]==1 for v in (u,neg(u))]
idx = {v:i for i,v in enumerate(short)}
roots = set(short)|{add(x,y) for x,y in combinations(axes,2) if x!=neg(y)}
rr = sorted(roots)
I = [1<<i for i in range(26)]
def cor(r):
    return I[24] if r in axes else I[25] ^ (I[24] if r.count(-1)%2 else 0)
def gen(r):
    m = I.copy()
    for j,s in enumerate(short):
        if s==neg(r):
            m[j] ^= cor(r) ^ I[idx[r]]
        else:
            p = 0
            while add(s,r,-p-1) in roots: p+=1
            k=1
            while (t:=add(s,r,k)) in roots:
                if comb(p+k,k)%2: m[j] ^= I[idx[t]]
                k+=1
    for j,n in ((24,r[0]),(25,sum(r)//2)):
        if n%2: m[j] ^= I[idx[r]]
    return m
def graph(r):
    a,b,c,d=r
    v=(a+b,a-b,c+d,c-d)
    return tuple(i//2 for i in v) if r not in short else v
def bracket(i,j):
    if i==j or i>=24 and j>=24: return 0
    if i>j: return bracket(j,i)
    r=short[i]
    if j>=24: return I[i] if (r[0] if j==24 else sum(r)//2)%2 else 0
    s=short[j]
    if r==neg(s): return cor(r)
    return I[idx[add(r,s)]] if add(r,s) in idx else 0
def arr(a):
    return "{"+",".join(arr(x) if isinstance(x,list) else str(x) for x in a)+"}"
simple = [add(e[1],e[2],-1), add(e[2],e[3],-1), e[3], (1,-1,-1,-1)]
with (work/"data.h").open("x") as f:
    for typ,name,v in [
        ("unsigned","roots[48][26]",[gen(r) for r in rr]),
        ("int","outer[48]",[rr.index(graph(r)) for r in rr]),
        ("int","simple[8]",[rr.index(v) for u in simple for v in (u,neg(u))]),
        ("int","positive[24]",[i for i,r in enumerate(rr) if r>neg(r)]),
        ("unsigned","bc[26][26]",[[bracket(i,j) for j in range(26)] for i in range(26)])]:
        f.write(typ+" "+name+"="+arr(v)+";\n")

src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <map>
#include <random>
#include <set>
#include <string>
#include <vector>
#include "data.h"
using namespace std;
using U=uint32_t;
using L=uint64_t;
using M=array<U,26>;
using V=vector<U>;
const U N=1u<<26,A=1u<<24,ODD=0x1555555;
const L G=3311126603366400ULL,D=1575353238220800ULL;
M id,root[48];
mt19937 rng(7619531);
int lo(U x){return __builtin_ctz(x);}
int hi(U x){return 31-__builtin_clz(x);}
U dual(U x){return ((x&ODD)<<1)|((x>>1)&ODD);}
int ip(U x,U y){return __builtin_parity(dual(x)&y);}
U act(const M&m,U x){U z=0;while(x){z^=m[lo(x)];x&=x-1;}return z;}
M mul(const M&a,const M&b){M z;for(int i=0;i<26;i++)z[i]=act(a,b[i]);return z;}
M pw(M a,int k){M b=id;while(k){if(k&1)b=mul(a,b);k>>=1;if(k)a=mul(a,a);}return b;}
struct Tab{
 U t[4][256]{};
 Tab(const M&m){for(int j=0;j<4;j++)for(U i=1;i<256;i++){
 int k=8*j+lo(i);t[j][i]=t[j][i&(i-1)]^(k<26?m[k]:0);}}
 U operator()(U x)const{return t[0][x&255]^t[1][x>>8&255]^t[2][x>>16&255]^t[3][x>>24];}
};
struct Basis{
 M m{},rep{};int n=0;
 bool add(U x,U label=0){while(x){int i=hi(x);if(!m[i]){m[i]=x;rep[i]=label;n++;return true;}x^=m[i];label^=rep[i];}return false;}
 U coordinates(U x)const{U s=0;while(x){int i=hi(x);if(!m[i])abort();x^=m[i];s^=rep[i];}return s;}
};
U pmul(U x,U y){U z=0;while(y){if(y&1)z^=x;x<<=1;y>>=1;}return z;}
U charpoly(const M&m){Basis b;U p=1;for(int i=0;i<26;i++){int start=b.n;U x=id[i];int k=0;
 while(b.add(x,1u<<b.n)){k++;x=act(m,x);}
 if(k)p=pmul(p,(1u<<k)^(b.coordinates(x)>>start));
}return p;}
U bracket(U x,U y){U s=0;while(x){int i=lo(x);x&=x-1;U v=y;while(v){s^=bc[i][lo(v)];v&=v-1;}}return s;}
U sq(U x){U s=x&(3u<<24);while(x){int i=lo(x);x&=x-1;U v=x;while(v){s^=bc[i][lo(v)];v&=v-1;}}return s;}
V omega;vector<unsigned char> inomega;
void init(){
 for(int i=0;i<26;i++)id[i]=1u<<i;
 for(int i=0;i<48;i++)copy(roots[i],roots[i]+26,root[i].begin());
 vector<Tab> tabs;for(int i:simple)tabs.emplace_back(root[i]);
 inomega.resize(N);omega.push_back(A);inomega[A]=1;
 for(size_t j=0;j<omega.size();j++)for(auto&t:tabs){
 U w=t(omega[j]);if(!inomega[w]){inomega[w]=1;omega.push_back(w);}}
 if(omega.size()!=69888)abort();
 // Equivariance checks for the extra tensors used only to prune centralizers.
 for(M&m:root)for(int j=0;j<26;j++)for(int k=0;k<26;k++){
 if(ip(m[j],m[k])!=ip(id[j],id[k])||bracket(m[j],m[k])!=act(m,bc[j][k])
 ||sq(m[j])!=act(m,sq(id[j])))abort();}
}
int fixed(const M&m){Tab t(m);int f=0;for(U x:omega)f+=t(x)==x;return f;}
int order(const M&m){M a=id;for(int i=1;i<=128;i++){a=mul(m,a);if(a==id)return i;}abort();}
using Key=vector<int>;
Key key(const M&m,const M&n,int o){
 Key s{o,(int)charpoly(m),(int)charpoly(n)};
 for(int k=1;k<o;k++)if(o%k==0){for(auto p:{&m,&n}){
 M y=pw(*p,k);Basis b;for(int i=0;i<26;i++)b.add(y[i]^id[i]);s.push_back(b.n);}}
 return s;
}
struct Rep {M m,n;int exp;string word;};
map<Key,Rep> discovered;
set<Key> covered;
void sample(const M&m,const M&n,const string&w,int k,int o){
 Key s=key(m,n,o);
 if(discovered.count(s)||covered.count(s))return;
 if(fixed(m)){covered.insert(s);return;}
 discovered.emplace(s,Rep{m,n,k,w});
}
void search(int rounds){
 for(int i=0;i<rounds;i++){
 M m=id,n=id;string w;
 auto extend=[&](int j){m=mul(m,root[j]);n=mul(n,root[outer[j]]);w+=char('A'+j);};
 if(i%4==0){for(int j:positive)if(rng()%2)extend(j);}
 else {for(int j=0;j<72;j++)extend(rng()%48);}
 int o=order(m);
 for(int k=1;k<o;k++)if(o%k==0)sample(pw(m,k),pw(n,k),w,k,o/k);
 }
}
// Independent canonical Lie expressions in one point and its g-translates.
// If these span the module, a centralizing element is determined by that
// point's image. Its possible images give a rigorous centralizer upper bound.
struct Expr{int i,j;}; // i=-1: seed; j=-1:g; j=-2:square; else bracket
struct Plan{vector<Expr> ex;V val;Basis b;V gram;};
Plan makeplan(const M&m,U seed){
 Plan p;
 auto add=[&](U x,int i,int j){if(!p.b.add(x))return;
 U bits=0;for(int k=0;k<(int)p.val.size();k++)bits|=U(ip(x,p.val[k]))<<k;
 p.gram.push_back(bits);p.val.push_back(x);p.ex.push_back({i,j});};
 add(seed,-1,0);
 for(int i=0;i<(int)p.val.size()&&p.b.n<26;i++){
 U x=p.val[i];add(act(m,x),i,-1);add(sq(x),i,-2);
 for(int j=0;j<i&&p.b.n<26;j++)add(bracket(x,p.val[j]),i,j);}
 return p;
}
pair<int,int> centralbound(const M&m){
 Tab t(m);Plan p;
 for(int i=0;i<25;i++){
 Plan q=makeplan(m,omega[rng()%omega.size()]);
 if(q.b.n>p.b.n)p=q;
 if(p.b.n==26)break;}
 if(p.b.n<26)return {p.b.n,0};
 Basis base;for(int i=0;i<26;i++)base.add(p.val[i],1u<<i);
 M coords;for(int i=0;i<26;i++)coords[i]=base.coordinates(id[i]);
 int count=0;
 for(U w:omega){M v{},d{};v[0]=w;d[0]=dual(w);bool ok=true;
 for(int k=1;k<26&&ok;k++){
 auto [i,j]=p.ex[k];U x=j==-1?t(v[i]):j==-2?sq(v[i]):bracket(v[i],v[j]);
 for(int l=0;l<k;l++)if(__builtin_parity(x&d[l])!=((p.gram[k]>>l)&1)){ok=false;break;}
 v[k]=x;d[k]=dual(x);}
 if(!ok)continue;
 M c;for(int i=0;i<26;i++)c[i]=act(v,coords[i]);
 if(mul(c,m)!=mul(m,c))continue;
 for(int i=0;i<26&&ok;i++){
 if(sq(c[i])!=act(c,sq(id[i])))ok=false;
 for(int j=0;j<i&&ok;j++)if(bracket(c[i],c[j])!=act(c,bc[i][j]))ok=false;}
 if(ok)count++;
 }
 return {26,count};
}
int main(int argc,char**argv){
 init();search(argc>1?atoi(argv[1]):1000);
 cerr<<"missed signatures "<<discovered.size()<<", covered signatures "<<covered.size()<<"\n";
 L lb=0;int index=0;
 for(auto&[s,r]:discovered){
 auto [rank,c]=centralbound(r.m);
 cout<<"R "<<++index<<" order "<<s[0]<<" rank "<<rank<<" cup "<<c<<" word "<<r.word<<" power "<<r.exp<<"\n"<<flush;
 if(c){if(G%c)cerr<<"nondivisor upper bound "<<c<<"\n";lb+=G/c;}
 }
 cout<<"Known D "<<D<<" sum lower bounds "<<lb<<" residual "<<(long long)D-(long long)lb<<"\n";
}
'''
(work/"search.cpp").write_text(src)
cmd = [cc,"-std=c++17","-O3","-march=native","search.cpp","-o","search"]
subprocess.run(cmd,cwd=work,check=True)
run = subprocess.run([str(work/"search"),"1300"],cwd=work,capture_output=True,
                     text=True,timeout=245)
print(run.stdout, run.stderr, "exit", run.returncode)
```
