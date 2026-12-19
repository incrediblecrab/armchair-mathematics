```python
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import numpy as np

axis = [tuple(2*s*(i==j) for j in range(4)) for i in range(4) for s in (1,-1)]
short = axis + list(product((1,-1),repeat=4))
long = [tuple(2*(s*(k==i)+t*(k==j)) for k in range(4))
        for i,j in combinations(range(4),2) for s,t in product((1,-1),repeat=2)]
roots = short + long
idx = {a:i for i,a in enumerate(short)}
A,B = 1<<24,1<<25
I = [1<<i for i in range(26)]
def root_matrix(a):
    cols = I[:]
    for i,b in enumerate(short):
        if all(x==-y for x,y in zip(a,b)):
            cols[i] ^= (A if a in axis else B ^ (A if a.count(-1)%2 else 0)) ^ (1<<idx[a])
        else:
            c = tuple(x+y for x,y in zip(a,b))
            if c in idx:
                cols[i] ^= 1<<idx[c]
    if a in idx:
        if a[0]%2: cols[24] ^= 1<<idx[a]
        if (sum(a)//2)%2: cols[25] ^= 1<<idx[a]
    return cols
mats = [root_matrix(a) for a in roots]
simple = [(0,2,-2,0),(0,0,2,-2),(0,0,0,2),(1,-1,-1,-1)]
S = np.array(simple).T
dual,pos = [],[]
for k,a in enumerate(roots):
    coeff = np.rint(np.linalg.solve(S,a)).astype(int)
    assert np.array_equal(S@coeff,a)
    if min(coeff)>=0: pos.append(k)
    if k>=24:
        assert all(i%2==0 for i in coeff[2:])
        coeff[2:] //= 2
    else:
        coeff[:2] *= 2
    dual.append(roots.index(tuple(S@coeff[::-1])))
assert all(dual[dual[i]]==i for i in range(48))
br = [[0]*26 for _ in I]
for i,a in enumerate(short):
    for j,b in enumerate(short):
        c = tuple(x+y for x,y in zip(a,b))
        if not any(c):
            br[i][j] = A if a in axis else B ^ (A if a.count(-1)%2 else 0)
        elif c in idx:
            br[i][j] = 1<<idx[c]
    if a[0]%2: br[i][24]=br[24][i]=1<<i
    if sum(a)//2%2: br[i][25]=br[25][i]=1<<i
def image(m,x):
    r = 0
    while x:
        t = x&-x
        r ^= m[t.bit_length()-1]
        x ^= t
    return r
def compose(l,r):
    return [image(l,v) for v in r]
E = [1<<i for i in range(8)]
def pairing(x,y):
    return (x & (((y&15)<<4)|(y>>4))).bit_count() & 1
def natural(a):
    vs = [1 << (i+4*(x<0)) for i,x in enumerate(a) if x]
    if len(vs)==1:
        v, = vs
        return [x ^ (v if pairing(v,x) else 0) for x in E]
    v,w = vs
    return [x ^ (v if pairing(w,x) else 0) ^ (w if pairing(v,x) else 0) for x in E]
pairs = [(natural(a),roots.index(a)) for a in long+axis]
trans,dt = {1:mats[0]},{1:mats[dual[0]]}
q = [1]
for v in q:
    for s,k in pairs:
        w = image(s,v)
        if w not in trans:
            q.append(w)
            trans[w] = compose(mats[k],compose(trans[v],mats[k]))
            dt[w] = compose(mats[dual[k]],compose(dt[v],mats[dual[k]]))
assert len(trans)==255
def lift(a):
    a = list(a)
    h,d = I,I
    fixed = []
    for j in (0,4,1,5,2,6,3,7):
        x,y = a[j],E[j]
        if x!=y:
            if pairing(x,y): steps = [x^y]
            else:
                z = next(z for z in range(1,256) if pairing(x,z) and pairing(y,z)
                         and all(not pairing(x^z,v) for v in fixed))
                steps = [x^z,z^y]
            for t in steps:
                h,d = compose(h,trans[t]),compose(d,dt[t])
                a = [v ^ (t if pairing(v,t) else 0) for v in a]
        fixed.append(y)
    assert a==E
    return h,d
cert = """
0102040810204080 47377612800
0102040811204080 185794560
0102048010204088 4354560
0102080410208040 8847360
0102408010200408 2949120
0102408010200488 69120
0102084010208004 92160
010240c810204c08 92160
01020c04102080c0 12960
010240c010200c08 4320
010240c010200cc8 3600
0104028010402008 147456
0104028010402088 13824
0120408010020488 4608
0120084010028004 3072
01200c04100280c0 864
012040c010020c08 288
012040c010020cc8 240
01060a02104080e0 12288
0120048c10066c84 36864
0104208010400288 576
0120648010260488 576
012060e010060c08 384
012008681026846c 384
0106028010406088 3888
012040c010220c08 432
012040c010220cc8 90
0104082010608026 72
01040a02104080a0 42
012060e810066c08 54
0201080420108040 737280
1004028001402008 49152
0201408020100488 1152
0201084020108004 6144
1020084001028004 1024
020140c820104c08 6144
02010c04201080c0 864
10200c04010280c0 288
020140c020100c08 288
102040c001020c08 96
020140c020100cc8 240
102040c001020cc8 80
10060a02014080e0 3072
1004208001400288 96
102060e001060c08 128
102008680126846c 128
1006028001406088 1296
102040c001220c08 144
102040c001220cc8 30
1004082001608026 24
10040a02014080a0 14
102060e801066c08 18
0305018020407088 384
1002468003364288 1152
0204080120408010 768
0210084020018004 512
021040c820014c08 512
02100c04200180c0 144
10320c04130280c0 144
021040c020010c08 48
103240c013020c08 48
021040c020010cc8 40
103240c013020cc8 40
1030708003060488 48
1004348013423688 48
0204081020408001 32
1030087803368404 32
03010c04203080c0 77760
030140c020300cc8 90
030140c020300c08 1728
1004082011608026 144
10040a02114080a0 21
102060e811066c08 27
0205080120408050 288
103040c003020cc8 30
0210085020058004 24
0204090120408090 15
03050901204080f0 300
103070f003060c08 20
1030087403068004 17
103070f803067cf0 17
""".strip().splitlines()
inp = [v for m in mats for v in m] + dual + pos + [v for row in br for v in row]
inp += [v for i in range(256) for v in trans.get(i,I)]
assert len(cert)==81 and sum(47377612800//int(row.split()[1]) for row in cert)==47377612800
for row in cert:
    name,c = row.split()
    a = list(bytes.fromhex(name))
    h,d = lift(a)
    inp += [name,c]+h+d

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint32_t;using L=int64_t;using M=array<U,26>;using Sig=vector<uint64_t>;
constexpr int N=69888;
constexpr L G=3311126603366400LL,D=1575353238220800LL,H=47377612800LL;
M I,R[48],T[256];int dual[48],pos[24];U bt[26][4][256],sqbyte[4][256];
int lo(U a){return __builtin_ctz(a);}
U ev(const M &m,U x){U z=0;while(x){z^=m[lo(x)];x&=x-1;}return z;}
M mul(const M &a,const M &b){M c;for(int i=0;i<26;i++)c[i]=ev(a,b[i]);return c;}
struct Tab{
 U t[4][256]{};
 void set(const M &m){for(int k=0;k<4;k++)for(int x=1;x<256;x++)
  t[k][x]=t[k][x&(x-1)]^((8*k+lo(x)<26)?m[8*k+lo(x)]:0);}
 U op(U x)const{return t[0][x&255]^t[1][x>>8&255]^t[2][x>>16&255]^t[3][x>>24];}
};
Tab rt[48];
U br(U x,U y){U z=0;while(x){auto &t=bt[lo(x)];x&=x-1;
 z^=t[0][y&255]^t[1][y>>8&255]^t[2][y>>16&255]^t[3][y>>24];}return z;}
U sq(U x){U z=0,p=0;for(int k=0;k<4;k++){U b=(x>>(8*k))&255,y=b<<(8*k);
 z^=sqbyte[k][b]^br(p,y);p^=y;}return z;}
U bm(U x){U z=0;while(x){int i=lo(x);x&=x-1;
 int j=i<8?(i^1):i<24?(8+((i-8)^15)):(i^1);z|=1u<<j;}return z;}
vector<U> om,omdual;unordered_map<U,int> ix;vector<M> tr,itr;
struct Basis{
 M p{},tr{};vector<U>b;
 U coords(U x)const{U r=0;while(x){int j=lo(x);if(!p[j])return ~0u;
 r^=tr[j];x^=p[j];}return r;}
 bool add(U x,U &rel){U y=x;rel=0;while(y){int j=lo(y);if(!p[j]){
 p[j]=y;tr[j]=rel^(1u<<b.size());b.push_back(x);return true;}
 rel^=tr[j];y^=p[j];}return false;}
};
bool inverse(const M &m,M &out){Basis b;U r;for(U v:m)if(!b.add(v,r))return false;
 for(int i=0;i<26;i++)out[i]=b.coords(I[i]);return true;}
U charpoly(const M &m){Basis b;U cp=1;for(U x:I){U rel;int old=b.b.size();
 if(!b.add(x,rel))continue;do{x=ev(m,x);}while(b.add(x,rel));
 U factor=(1u<<(b.b.size()-old))^(rel>>old),t=0;
 while(factor){t^=cp<<lo(factor);factor&=factor-1;}cp=t;}return cp;}
int rk1(const M &m){U p[26]{};int n=0;for(int k=0;k<26;k++){U y=m[k]^I[k];
 while(y){int j=lo(y);if(!p[j]){p[j]=y;n++;break;}y^=p[j];}}return n;}
Sig coarse(const M &x,const M &y){Sig k;
 for(const M *a:{&x,&y}){k.push_back(charpoly(*a));M p=*a;
 for(int j=0;j<4;j++){k.push_back(rk1(p));p=mul(p,p);}
 p=mul(mul(*a,*a),*a);k.push_back(rk1(p));k.push_back(rk1(mul(p,p)));}return k;}
map<M,int> tlookup;
int bp(int x,int y){return __builtin_parity(x&(((y&15)<<4)|(y>>4)));}
bool inH(const M &m){
 if(m[24]!=I[24])return false;M inv;if(!inverse(m,inv))return false;
 int a[8];
 for(int j=0;j<8;j++){auto it=tlookup.find(mul(m,mul(T[1<<j],inv)));
 if(it==tlookup.end())return false;a[j]=it->second;}
 for(int j=0;j<8;j++)for(int i=0;i<j;i++)
 if(bp(a[i],a[j])!=bp(1<<i,1<<j))return false;
 M h=I;vector<int> fixed;
 for(int j:{0,4,1,5,2,6,3,7}){int x=a[j],y=1<<j;
 if(x!=y){vector<int> ts;if(bp(x,y))ts={x^y};
 else {int z=1;for(;z<256;z++)if(bp(x,z)&&bp(y,z)&&
 all_of(fixed.begin(),fixed.end(),[&](int t){return !bp(t,x^z);}))break;
 if(z==256)return false;ts={x^z,z^y};}
 for(int t:ts){h=mul(h,T[t]);for(int &v:a)if(bp(t,v))v^=t;}}
 fixed.push_back(y);}return h==m;
}
struct Op{int a,b;U rel;bool fresh;};
struct Rec{int seed=-1;uint64_t bin=0;vector<Op> op;M ico;};
Rec recipe(const Tab &g,int x,uint64_t bin){Basis b;U rel;b.add(om[x],rel);
 Rec r;r.bin=bin;
 auto add=[&](int i,int j,U z){U w;bool f=b.add(z,w);r.op.push_back({i,j,w,f});};
 for(int i=0;i<(int)b.b.size();i++){U u=b.b[i];add(i,-1,g.op(u));add(i,-2,sq(u));
 for(int j=0;j<i;j++)add(i,j,br(u,b.b[j]));}
 if(b.b.size()==26){r.seed=x;for(int i=0;i<26;i++)r.ico[i]=b.coords(I[i]);}return r;
}
bool intertwine(const Tab &g,int w,const Rec &r,M &out){
 M b{};b[0]=om[w];int n=1;
 for(const auto &o:r.op){U x=b[o.a],z=o.b==-1?g.op(x):o.b==-2?sq(x):br(x,b[o.b]);
 if(o.fresh)b[n++]=z;else if(ev(b,o.rel)!=z)return false;}
 out=mul(b,r.ico);
 return inH(mul(itr[w],mul(out,tr[r.seed])));
}
struct Col{int order=1,fix=0;map<uint64_t,vector<int>> bins;};
Col color(const M &m){Tab g;g.set(m);vector<int> perm(N);
 for(int i=0;i<N;i++)perm[i]=ix.at(g.op(om[i]));
 vector<char> seen(N);Col c;
 for(int i=0;i<N;i++)if(!seen[i]){vector<int> cy;
 for(int j=i;!seen[j];j=perm[j]){seen[j]=1;cy.push_back(j);}
 int l=cy.size();c.order=lcm(c.order,l);c.fix+=l==1;
 uint64_t k=l;for(int j=1;j<=l/2;j++)k=(k<<1)|__builtin_parity(omdual[i]&om[cy[j]]);
 k=(k<<8)|l;auto &v=c.bins[k];v.insert(v.end(),cy.begin(),cy.end());}return c;}
void pack(Sig &s,const Col &c){s.push_back(c.bins.size());
 for(auto &p:c.bins){s.push_back(p.first);s.push_back(p.second.size());}}
Rec getrec(const Tab &g,const Col &c){vector<pair<int,uint64_t>> bins;
 for(auto &p:c.bins)bins.push_back({p.second.size(),p.first});sort(bins.begin(),bins.end());
 mt19937 rng(481);for(auto [n,k]:bins){auto &v=c.bins.at(k);
 for(int j=0;j<min(16,n);j++){auto r=recipe(g,v[n<=16?j:rng()%n],k);
 if(r.seed!=-1)return r;}}return Rec{};}
L centralizer(const Tab &g,const Col &c,const Rec &r){
 if(r.seed==-1)return 0;auto &v=c.bins.at(r.bin);
 vector<char> done(N);done[r.seed]=1;vector<int> orb={r.seed};vector<Tab> gens;
 for(int w:v)if(!done[w]){M h;if(!intertwine(g,w,r,h))continue;
 gens.emplace_back();gens.back().set(h);
 for(unsigned i=0;i<orb.size();i++)for(auto &t:gens){auto j=ix.at(t.op(om[orb[i]]));
 if(!done[j]){orb.push_back(j);done[j]=1;}}
 }return orb.size();
}
struct P{M m,d;string name;L c;int order;Rec rec;bool other=false;};
map<Sig,vector<P>> both;map<Sig,vector<P>> fromH;
L mass=0;int unknown=0,serial=0;map<Sig,int> pre;
void examine(const M &m,const M &d,const string &word,int cap){
 Sig s=coarse(m,d);if(pre[s]++>=cap)return;
 Col c=color(m);if(c.fix)return;Col e=color(d);if(e.fix)return;
 pack(s,c);pack(s,e);
 Tab t,u;t.set(m);u.set(d);
 for(auto &p:both[s]){if(p.rec.seed==-1)return;
 auto &col=p.other?e:c;auto &mat=p.other?u:t;M h;
 for(int i:col.bins.at(p.rec.bin))if(intertwine(mat,i,p.rec,h))return;}
 auto r=getrec(t,c);bool swap=false;if(r.seed==-1){r=getrec(u,e);swap=true;}
 L z=centralizer(swap?u:t,swap?e:c,r);if(z){assert(G%z==0);mass+=G/z;}else unknown++;
 both[s].push_back({m,d,word,z,c.order,r,swap});
 cout<<"B"<<++serial<<" order "<<c.order<<" C "<<z<<" word "<<word
     <<" remaining "<<D-mass<<endl;assert(mass<=D);
}
int main(){
 for(int i=0;i<26;i++)I[i]=1u<<i;
 for(auto &m:R)for(auto &x:m)cin>>x;for(auto &x:dual)cin>>x;for(auto &x:pos)cin>>x;
 for(int i=0;i<26;i++){M b;for(auto &x:b)cin>>x;Tab t;t.set(b);
 for(int k=0;k<4;k++)copy(t.t[k],t.t[k]+256,bt[i][k]);}
 for(int k=0;k<4;k++)for(U s=1;s<(k==3?4u:256u);s++){
 U t=1u<<(8*k+lo(s)),r=(s&(s-1))<<(8*k);
 sqbyte[k][s]=sqbyte[k][s&(s-1)]^br(t,r)^(t&(I[24]|I[25]));}
 for(auto &m:R)for(int i=0;i<26;i++){
 assert(sq(m[i])==ev(m,sq(I[i])));
 assert(bm(m[i])==ev([&](){M a{};for(int j=0;j<26;j++)for(int k=0;k<26;k++)
 if(m[k]&I[j])a[j]|=I[k];return a;}(),bm(I[i])));
 for(int j=0;j<i;j++)assert(br(m[i],m[j])==ev(m,br(I[i],I[j])));}
 for(int i=0;i<48;i++)rt[i].set(R[i]);for(int i=0;i<256;i++){
 for(auto &x:T[i])cin>>x;if(i)tlookup[T[i]]=i;}
 ix.reserve(2*N);om.reserve(N);tr.reserve(N);itr.reserve(N);
 om={I[24]};ix[om[0]]=0;tr.push_back(I);itr.push_back(I);
 for(unsigned i=0;i<om.size();i++)for(int j=0;j<48;j++){U w=rt[j].op(om[i]);
 if(ix.emplace(w,om.size()).second){M a;for(int k=0;k<26;k++)a[k]=rt[j].op(tr[i][k]);
 tr.push_back(a);itr.push_back(mul(itr[i],R[j]));om.push_back(w);}}
 assert(om.size()==N);for(U v:om)omdual.push_back(bm(v));
 for(int i=0;i<81;i++){P p;cin>>p.name>>p.c;for(auto &x:p.d)cin>>x;for(auto &x:p.m)cin>>x;
 assert(inH(p.d));Col c=color(p.m);if(c.fix)continue;Col e=color(p.d);assert(e.fix);
 auto s=coarse(p.m,p.d);pack(s,c);pack(s,e);p.order=c.order;
 // p.c becomes the ambient mass contributed by this graph-dual H-class.
 assert((G/p.c)%e.fix==0);p.c=G/p.c/e.fix;mass+=p.c;fromH[s].push_back(p);}
 for(auto &kv:fromH){L total=0;for(auto &p:kv.second)total+=p.c;
 cout<<"Hdual profile order "<<kv.second[0].order<<" mass "<<total;
 if(kv.second.size()==1){assert(G%total==0);cout<<" C "<<G/total;}
 cout<<" Hlabels";for(auto &p:kv.second)cout<<" "<<p.name;cout<<endl;}
 cout<<"exact mass omitted only on the chosen side "<<mass<<endl;
 string abc="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuv";
 mt19937 rng(130021);
 auto start=chrono::steady_clock::now();
 for(int it=0;it<110000&&mass<D;it++){
 if(it%32==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>222)break;
 M m=I,d=I;string word;
 auto put=[&](int j){word+=abc[j];for(int i=0;i<26;i++){
 m[i]=rt[j].op(m[i]);d[i]=rt[dual[j]].op(d[i]);}};
 switch(it%6){
 case 0: for(int j:pos)if(rng()&1)put(j);break;
 case 1:{int k=1+rng()%18;while(k--)put(rng()%48);break;}
 case 2:{int k=1+rng()%24;while(k--){int j=rng()%48;
 int neg=j<8?(j^1):j<24?8+((j-8)^15):24+((j-24)^3);
 put(j);put(neg);put(j);}break;}
 default:{int k=28+rng()%64;while(k--)put(rng()%48);}}
 examine(m,d,word,16);
 if(it%5==1&&mass<D){M a=m,b=d;int j=2+rng()%8;
 for(int i=1;i<j;i++){a=mul(a,m);b=mul(b,d);}
 examine(a,b,"("+word+")^"+to_string(j),24);}
 }
 cout<<"distinct both-omitted representatives "<<serial<<" without certified C "<<unknown
     <<" unaccounted ambient mass "<<D-mass<<endl;
}
'''
with TemporaryDirectory() as td:
    source,exe = Path(td)/"classcheck.cpp",Path(td)/"classcheck"
    source.write_text(src)
    subprocess.run(["c++","-std=c++17","-O3",str(source),"-o",str(exe)],check=True)
    subprocess.run([str(exe)],input=" ".join(map(str,inp)),text=True,check=True,timeout=265)
```
