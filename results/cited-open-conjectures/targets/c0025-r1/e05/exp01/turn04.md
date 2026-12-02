```python
from itertools import product, combinations
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

def neg(x): return tuple(-a for a in x)
def add(x,y,k=1): return tuple(a+k*b for a,b in zip(x,y))
e=[tuple(2*int(i==j) for j in range(4)) for i in range(4)]
axes=[v for u in e for v in (u,neg(u))]
short=axes+[v for u in product((-1,1),repeat=4) if u[0]==1 for v in (u,neg(u))]
idx={v:i for i,v in enumerate(short)}
roots=set(short)|{add(x,y) for x,y in combinations(axes,2) if x!=neg(y)}
rr=sorted(roots)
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
def graph(r):
    a,b,c,d=r
    v=(a+b,a-b,c+d,c-d)
    return v if r in short else tuple(i//2 for i in v)
def bracket(i,j):
    if i==j or i>=24 and j>=24: return 0
    if i>j: return bracket(j,i)
    r=short[i]
    if j>=24: return I[i] if (r[0] if j==24 else sum(r)//2)%2 else 0
    s=short[j]
    return cor(r) if r==neg(s) else I[idx[add(r,s)]] if add(r,s) in idx else 0
def arr(a):
    return "{"+",".join(arr(x) if isinstance(x,list) else str(x) for x in a)+"}"
simple=[add(e[i],e[i+1],-1) for i in range(3)]+[e[3],(1,-1,-1,-1)]
header=""
for typ,name,v in [
    ("unsigned","roots[48][26]",[gen(r) for r in rr]),
    ("int","outer[48]",[rr.index(graph(r)) for r in rr]),
    ("int","sim[10]",[rr.index(v) for u in simple for v in (u,neg(u))]),
    ("int","pos[24]",[i for i,r in enumerate(rr) if r>neg(r)]),
    ("unsigned","bc[26][26]",[[bracket(i,j) for j in range(26)] for i in range(26)])]:
    header+=typ+" "+name+"="+arr(v)+";\n"

# Exact H-classes from turn 1; each matrix is given by its eight columns.
data="""0102040810204080 1
01020408102040c0 255
01020408102080c0 10880
0102040840801020 5355
0102040820108040 16065
01020408201080c0 685440
0102040840a05020 3655680
0102040840802010 514080
010204082070e040 514080
0102040840802030 10967040
0102040840a02070 13160448
0102102004088040 321300
01021020040880c0 3427200
01020804201080c0 10281600
0102080440a05020 54835200
0102080440802010 15422400
0102080440802030 164505600
0102080440a02070 197406720
01021028140880c0 12185600
0102080c40802010 82252800
0102080c2070e040 82252800
0102080c40802030 109670400
0102080c40a02070 526417920
0102102840885408 3855600
010208141078d090 1285200
0102102840801408 1128038400
0102102040880844 123379200
01021028085cc840 123379200
010210284080081c 658022400
010210204080080c 877363200
0408010240801020 64260
0201102004088040 963900
04080102201080c0 41126400
0408010240a05020 54835200
0201080440a05020 164505600
0408010240802010 7711200
0201080440802010 46267200
040801022070e040 7711200
0408010240802030 164505600
0201080440802030 493516800
0408010240a02070 197406720
0201080440a02070 592220160
02011028140880c0 36556800
0201080c40802010 493516800
0201080c40802030 329011200
0201080c40a02070 1579253760
0201102840885408 15422400
0201102840801408 3384115200
0201102040880844 370137600
02011028085cc840 370137600
020110284080081c 1974067200
020110204080080c 2632089600
040a050240a05020 609280
040a050240802010 329011200
040a05022070e040 329011200
040a050240802030 27417600
040a050240a02070 526417920
0203102840885408 123379200
020308141078d090 41126400
0203102840801408 2256076800
0203102040880844 987033600
02031028085cc840 987033600
020310284080081c 329011200
020310204080080c 1754726400
0408102040800102 61689600
0408020140802010 92534400
02070e0440802010 92534400
0408020140802030 987033600
02070e0440802030 987033600
0408020140a02070 1184440320
02070e0440a02070 1184440320
0408102240801102 164505600
0408020340a02070 1579253760
040a102040800502 3158507520
040a102240825502 157925376 1
0408102040800201 1480550400
040a10200247c240 1480550400
0408102040800203 1974067200
0408102240800213 2368880640
0408102040820243 2786918400
040a102240800217 2786918400"""
data="\n".join(" ".join(line.split()[:2]) for line in data.splitlines())
assert sum(int(line.split()[1]) for line in data.splitlines())==47377612800

cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <map>
#include <random>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
#include "data.h"
using namespace std;
using U=uint32_t;using L=uint64_t;using M=array<U,26>;using Q=array<U,8>;
using V=vector<U>;
const U A=1u<<24;const L G=3311126603366400ULL,H=47377612800ULL,D=1575353238220800ULL;
M id,root[48];mt19937 rng(7619531);
int lo(U x){return __builtin_ctz(x);}int hi(U x){return 31-__builtin_clz(x);}
U dual(U x){return ((x&0x1555555)<<1)|((x>>1)&0x1555555);}
int ip(U x,U y){return __builtin_parity(dual(x)&y);}
template<size_t n> U act(const array<U,n>&m,U x){U z=0;while(x){z^=m[lo(x)];x&=x-1;}return z;}
M mul(const M&a,const M&b){M c;for(int i=0;i<26;i++)c[i]=act(a,b[i]);return c;}
M pw(M a,int k){M b=id;while(k){if(k&1)b=mul(a,b);k>>=1;if(k)a=mul(a,a);}return b;}
struct Tab{U t[4][256]{};Tab(const M&m){for(int j=0;j<4;j++)for(U i=1;i<256;i++){
 int k=8*j+lo(i);t[j][i]=t[j][i&(i-1)]^(k<26?m[k]:0);}}
 U operator()(U x)const{return t[0][x&255]^t[1][x>>8&255]^t[2][x>>16&255]^t[3][x>>24];}};
struct B{M m{},r{};int n=0;
 bool add(U x,U v=0){while(x){int i=hi(x);if(!m[i]){m[i]=x;r[i]=v;n++;return true;}x^=m[i];v^=r[i];}return false;}
 U coord(U x)const{U s=0;while(x){int i=hi(x);assert(m[i]);x^=m[i];s^=r[i];}return s;}
};
U pmul(U x,U y){U z=0;while(y){if(y&1)z^=x;x<<=1;y>>=1;}return z;}
U charpoly(const M&m){B b;U p=1;for(int i=0;i<26;i++){int a=b.n,k=0;U x=id[i];
 while(b.add(x,1u<<b.n)){k++;x=act(m,x);}if(k)p=pmul(p,(1u<<k)^(b.coord(x)>>a));}return p;}
U br(U x,U y){U s=0;while(x){int i=lo(x);x&=x-1;U v=y;while(v){s^=bc[i][lo(v)];v&=v-1;}}return s;}
U sq(U x){U s=x&(3u<<24);while(x){int i=lo(x);x&=x-1;U v=x;while(v){s^=bc[i][lo(v)];v&=v-1;}}return s;}
Q quot(const M&m){Q q;for(int i=0;i<8;i++){assert(!(m[i]&~(255u|A)));q[i]=m[i]&255;}return q;}
V om;vector<M> tr,itr;
void init(){for(int i=0;i<26;i++)id[i]=1<<i;for(int j=0;j<48;j++)copy(roots[j],roots[j]+26,root[j].begin());
 unordered_map<U,int> seen;seen[A]=0;om={A};tr={id};itr={id};
 om.reserve(69888);tr.reserve(69888);itr.reserve(69888);
 for(size_t i=0;i<om.size();i++)for(int j:sim){U w=act(root[j],om[i]);
 if(seen.emplace(w,om.size()).second){om.push_back(w);tr.push_back(mul(root[j],tr[i]));itr.push_back(mul(itr[i],root[j]));}}
 assert(om.size()==69888);
 for(M&m:root)for(int j=0;j<26;j++)for(int k=0;k<26;k++)
 assert(ip(m[j],m[k])==ip(id[j],id[k])&&br(m[j],m[k])==act(m,bc[j][k])&&sq(m[j])==act(m,sq(id[j])));
}
bool hit(const M&m){Tab t(m);for(U v:om)if(t(v)==v)return true;return false;}
int order(const M&m){M a=id;for(int i=1;i<=128;i++){a=mul(m,a);if(a==id)return i;}abort();}
using Pair=pair<M,M>;Pair T[256];
void lifts(){V todo{64};T[64]={root[sim[6]],root[outer[sim[6]]]};
 for(size_t i=0;i<todo.size();i++){U v=todo[i];for(int j=0;j<8;j++){
 M m=root[sim[j]],n=root[outer[sim[j]]];U w=act(quot(m),v);
 if(!T[w].first[0]){T[w]={mul(m,mul(T[v].first,m)),mul(n,mul(T[v].second,n))};todo.push_back(w);}}}
 assert(todo.size()==255);}
Pair lift(Q q){auto orig=q;M m=id,n=id;for(int i=0;i<8;i++){U x=q[i],y=id[i];if(x==y)continue;
 V vs;if(ip(x,y))vs={x^y};else{U z=1;for(;z<256;z++){
 if(!ip(x,z)||!ip(y,z))continue;bool ok=true;for(int j=0;j<i;j++)if(ip(x^z,id[j]))ok=false;if(ok)break;}
 assert(z<256);vs={x^z,z^y};}
 for(U v:vs){for(U&t:q)if(ip(t,v))t^=v;m=mul(m,T[v].first);n=mul(n,T[v].second);}}
 assert(quot(m)==orig);return {m,n};}
V hkey(const Q&q){V s;U t[256];t[0]=0;for(U i=1;i<256;i++)t[i]=t[i&(i-1)]^q[lo(i)];
 for(U v=0;v<256;v++){B b;U x=v,gram=0;int k=0;
 while(b.add(x,1u<<k)){gram|=ip(v,x)<<k;k++;x=t[x];}
 s.push_back(((1u<<k)^b.coord(x))<<8|gram);}
 sort(s.begin(),s.end());return s;}
vector<Q> qs;vector<L> hs;vector<string> names;map<V,vector<int>> bykey;
bool hconj(const Q&p,const Q&q,B b,B c,V u,V v){
 if(b.n==8)return true;
 U x=1;while(true){B t=b;if(t.add(x))break;x++;}
 for(U y=1;y<256;y++){U a=x,z=y;B e=b,f=c;V l=u,r=v;bool good=true;
 for(;;){bool en=e.add(a,1u<<e.n),fn=f.add(z,1u<<f.n);
 if(en!=fn){good=false;break;}if(!en){if(e.coord(a)!=f.coord(z))good=false;break;}
 for(size_t j=0;j<l.size();j++)if(ip(l[j],a)!=ip(r[j],z)){good=false;break;}
 if(!good)break;l.push_back(a);r.push_back(z);a=act(p,a);z=act(q,z);}
 if(good&&hconj(p,q,e,f,l,r))return true;}
 return false;
}
map<Q,int> cacheq;
int identify(const Q&q){if(cacheq.count(q))return cacheq[q];auto it=bykey.find(hkey(q));assert(it!=bykey.end());
 auto&v=it->second;if(v.size()==1)return cacheq[q]=v[0];
 for(int j:v)if(hconj(q,qs[j],B{},B{},V{},V{}))return cacheq[q]=j;abort();}
L graphpart(){
 string s;L sz;while(cin>>s>>sz){Q q;for(int i=0;i<8;i++)q[i]=stoul(s.substr(2*i,2),nullptr,16);
 bykey[hkey(q)].push_back(qs.size());names.push_back(s);qs.push_back(q);hs.push_back(sz);}
 assert(qs.size()==81);V seen(81);L result=0;
 for(int i=0;i<81;i++)if(!seen[i]){
 auto [m,n]=lift(qs[i]);if(hit(n))continue;map<int,int> counts;Tab t(m);
 for(int j=0;j<(int)om.size();j++)if(t(om[j])==om[j])
 counts[identify(quot(mul(itr[j],mul(m,tr[j]))))]++;
 assert(counts.count(i));L cent=(H/hs[i])*counts[i];
 for(auto [j,k]:counts){assert(!seen[j]&&(H/hs[j])*k==cent);seen[j]=1;}
 assert(G%cent==0);result+=G/cent;
 cout<<"GRAPH "<<names[i]<<" order "<<order(m)<<" centralizer "<<cent<<" size "<<G/cent<<" fusion";
 for(auto [j,k]:counts)cout<<" "<<j+1;cout<<"\n";
 }cout<<"GRAPH MASS "<<result<<" DOUBLE TARGET "<<D-result<<endl;return result;
}
struct E{int i,j;};struct Plan{vector<E> ex;V val,gram;B b;};
Plan makeplan(const M&m,U v){Plan p;
 auto add=[&](U x,int i,int j){if(!p.b.add(x))return;U h=0;
 for(int l=0;l<(int)p.val.size();l++)h|=U(ip(x,p.val[l]))<<l;
 p.ex.push_back({i,j});p.val.push_back(x);p.gram.push_back(h);};
 add(v,-1,0);for(int i=0;i<(int)p.val.size()&&p.b.n<26;i++){
 U x=p.val[i];add(act(m,x),i,-1);add(sq(x),i,-2);
 for(int j=0;j<i&&p.b.n<26;j++)add(br(x,p.val[j]),i,j);}return p;}
struct Test{Plan p;M coords;bool flip=false;
 Test(const M&m,const M&n){for(int j=0;j<100&&p.b.n<26;j++){bool f=j%2;auto q=makeplan(f?n:m,om[rng()%om.size()]);
 if(q.b.n>p.b.n){p=q;flip=f;}}
 if(p.b.n==26){B b;for(int i=0;i<26;i++)b.add(p.val[i],1u<<i);
 for(int i=0;i<26;i++)coords[i]=b.coord(id[i]);}}
 int transport(const M&m,const M&target,bool justone){if(p.b.n!=26)return -1;
 Tab t(target);int cnt=0;for(U w:om){M v,d;v[0]=w;d[0]=dual(w);bool ok=true;
 for(int k=1;k<26&&ok;k++){auto [i,j]=p.ex[k];U x=j==-1?t(v[i]):j==-2?sq(v[i]):br(v[i],v[j]);
 for(int l=0;l<k;l++)if(__builtin_parity(x&d[l])!=((p.gram[k]>>l)&1)){ok=false;break;}v[k]=x;d[k]=dual(x);}
 if(!ok)continue;M c;for(int i=0;i<26;i++)c[i]=act(v,coords[i]);if(mul(c,m)!=mul(target,c))continue;
 for(int i=0;i<26&&ok;i++){if(sq(c[i])!=act(c,sq(id[i])))ok=false;
 for(int j=0;j<i&&ok;j++)if(br(c[i],c[j])!=act(c,bc[i][j]))ok=false;}
 if(ok){if(justone)return 1;cnt++;}}
 return cnt;}
};
V key(const M&m,const M&n,int o){V s{(U)o,charpoly(m),charpoly(n)};
 for(int k=1;k<o;k++)if(o%k==0)for(auto p:{&m,&n}){M a=pw(*p,k);B b;
 for(int i=0;i<26;i++)b.add(a[i]^id[i]);s.push_back(b.n);}return s;}
struct Cl{M m;Test test;Cl(const M&a,const M&b):test(a,b){m=test.flip?b:a;}};
map<V,vector<Cl>> reps;map<V,int> tried;L subtotal=0,goal;
void scan(const M&m,const M&n,const string&w,int k,int o){
 V s=key(m,n,o);if(tried[s]>=22||hit(m)||hit(n))return;tried[s]++;
 auto&list=reps[s];for(auto&c:list)if(c.test.p.b.n<26||c.test.transport(c.m,c.test.flip?n:m,true)>0)return;
 list.emplace_back(m,n);auto&c=list.back();int up=c.test.transport(c.m,c.m,false);
 if(up>0){assert(G%up==0);subtotal+=G/up;}assert(subtotal<=goal);
 cout<<"DOUBLE order "<<o<<" rank "<<c.test.p.b.n<<" cup "<<up<<" word "<<w<<" power "<<k
 <<" remaining "<<goal-subtotal<<endl;
}
int main(){init();lifts();goal=D-graphpart();
 for(int i=0;i<14000&&subtotal!=goal;i++){
 M m=id,n=id;string w;auto ex=[&](int j){m=mul(m,root[j]);n=mul(n,root[outer[j]]);w+=char('A'+j);};
 if(i<420||i%4==0){int cut=1+rng()%7;for(int j:pos)if(rng()%8<(U)cut)ex(j);}
 else for(int j=0;j<56;j++)ex(rng()%48);
 int o=order(m);for(int k=1;k<o;k++)if(o%k==0)scan(pw(m,k),pw(n,k),w,k,o/k);
 }cout<<"FINAL residual "<<goal-subtotal<<endl;}
'''
with TemporaryDirectory(prefix="f4-one-run-") as d:
    p=Path(d)
    (p/"data.h").write_text(header)
    (p/"main.cpp").write_text(cpp)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","-march=native",
                    "main.cpp","-o","f4"],check=True,cwd=p)
    try:
        run=subprocess.run(["./f4"],cwd=p,input=data,text=True,capture_output=True,timeout=275)
        print(run.stdout,run.stderr,"exit",run.returncode)
    except subprocess.TimeoutExpired as ex:
        print((ex.stdout or b"").decode(),"Time limit; only the printed class bounds are certified.")
```
