```python
# Independently check the published count of 33 by distinguishing actual
# derangements. All signatures below are ambient conjugacy invariants.
from itertools import product, combinations
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from sympy import Matrix

short = [tuple(2*s if i==j else 0 for j in range(4))
         for i in range(4) for s in (1,-1)]
long = [tuple(a if k==i else b if k==j else 0 for k in range(4))
        for i,j in combinations(range(4),2) for a,b in product((2,-2),repeat=2)]
R = short+long+list(product((1,-1),repeat=4))
ix = {a:i for i,a in enumerate(R)}
simple = [(0,2,-2,0),(0,0,2,-2),(0,0,0,2),(1,-1,-1,-1)]
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def add(x,y,t): return tuple(a+t*b for a,b in zip(x,y))
def neg(x): return tuple(-a for a in x)
def cr(x): return Matrix([8*a//dot(x,x) for a in x])
ci = Matrix.hstack(*(cr(x) for x in simple)).inv()
# First 26 coordinates are an invariant submodule; last 26 give the quotient.
order = [i for i,a in enumerate(R) if dot(a,a)==4]+[50,51]
order += [i for i in range(52) if i not in order]
def root(a):
    cols = [1<<i for i in range(52)]
    for i,b in enumerate(R):
        if b==neg(a):
            cols[i] ^= (1<<ix[a]) ^ sum((int(x)%2)<<(48+j) for j,x in enumerate(ci*cr(a)))
        elif b!=a:
            p = 0
            while add(b,a,-p-1) in ix: p += 1
            k = 1
            while (w:=add(b,a,k)) in ix:
                if comb(p+k,k)%2: cols[i] ^= 1<<ix[w]
                k += 1
    for j,b in enumerate(simple):
        if (2*dot(a,b)//dot(b,b))%2: cols[48+j] ^= 1<<ix[a]
    cs = [sum(((cols[i]>>j)&1)<<k for k,j in enumerate(order)) for i in order]
    assert all(c<1<<26 for c in cs[:26])
    return cs
data = [str(x) for a in R for x in root(a)]
data += [str(ix[a]) for s in simple for a in (s,neg(s))]
data += [str(i) for i,a in enumerate(R) if next(x for x in a if x)>0]

cpp = r'''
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
#include <vector>
using namespace std;
using u=uint32_t; using w=uint64_t;
using M=array<w,52>; using V=array<u,26>;
using Sig=vector<unsigned>;
M I,X[48]; int simple[8],pos[24];
vector<int> extras[48][52];
mt19937 rng(69888);
int pick(int n){return int(rng()%n);}
M append(const M& g,int a){
    M h=g;
    for(int j=0;j<52;j++)for(int k:extras[a][j])h[j]^=g[k];
    return h;
}
template<class T,int N> struct Tab {
    T t[(N+7)/8][256];
    Tab(const array<T,N>& m){
        for(int i=0;i<N;i+=8){
            T* v=t[i/8];v[0]=0;
            for(int j=0;j<8 && i+j<N;j++)for(int k=0;k<(1<<j);k++)
                v[k+(1<<j)]=v[k]^m[i+j];
        }
    }
    T operator()(T x) const {
        T z=0;
        for(int j=0;j<(N+7)/8;j++){z^=t[j][x&255];x>>=8;}
        return z;
    }
};
M mul(const M& a,const M& b){
    Tab<w,52> t(a); M h;
    for(int j=0;j<52;j++)h[j]=t(b[j]); return h;
}
V module(const M& g,int h){
    V a;
    for(int i=0;i<26;i++)a[i]=h?u(g[26+i]>>26):u(g[i]);
    return a;
}
struct Orbit {
    vector<w> bits; vector<u> pt;
    bool contains(u a)const{return (bits[a>>6]>>(a&63))&1;}
    void add(u a){if(!contains(a)){bits[a>>6]|=w(1)<<(a&63);pt.push_back(a);}}
    void build(int h,u v){
        vector<Tab<u,26>> gen;
        for(int i:simple)gen.emplace_back(module(X[i],h));
        bits.assign(1<<20,0);add(v);
        for(size_t j=0;j<pt.size();j++)for(auto& t:gen)add(t(pt[j]));
    }
} orb[2][2];
vector<u> kernel(const V& a){
    u p[26]={},c[26]={};vector<u> b;
    for(int j=0;j<26;j++){
        u y=a[j]^(1u<<j),z=1u<<j;
        while(y){
            int k=31-__builtin_clz(y);
            if(!p[k]){p[k]=y;c[k]=z;break;}
            y^=p[k];z^=c[k];
        }
        if(!y)b.push_back(z);
    }
    return b;
}
unsigned fixed(const V& a,const vector<u>& b,const Orbit& o){
    if(b.size()==26)return o.pt.size();
    unsigned s=0;
    if(b.size()<=14){
        u v=0;
        for(unsigned j=1;j<(1u<<b.size());j++){
            v^=b[__builtin_ctz(j)];s+=o.contains(v);
        }
    }else{
        Tab<u,26> t(a);
        for(u v:o.pt)s+=t(v)==v;
    }
    return s;
}
u polymul(u a,u b){u r=0;while(b){if(b&1)r^=a;a<<=1;b>>=1;}return r;}
u charpoly(const V& a){
    Tab<u,26> t(a);u p[26]={},res=1;
    for(int i=0;i<26;i++){
        u y=1u<<i;
        while(y){int k=31-__builtin_clz(y);if(!p[k])break;y^=p[k];}
        if(!y)continue;
        u tags[26]={},v=y;
        for(int j=0;;j++){
            y=v;u z=1u<<j;
            while(y){
                int k=31-__builtin_clz(y);
                if(!p[k]){p[k]=y;tags[k]=z;break;}
                y^=p[k];z^=tags[k];
            }
            if(!y){res=polymul(res,z);break;}
            v=t(v);
        }
    }
    assert(res>>26==1);return res;
}
unsigned nullity(const M& a){
    w p[52]={};unsigned d=0;
    for(int i=0;i<52;i++){
        w v=a[i]^(w(1)<<i);
        while(v){int k=63-__builtin_clzll(v);if(!p[k]){p[k]=v;break;}v^=p[k];}
        d+=!v;
    }
    return d;
}
set<Sig> cert;
void inspect(const M& g){
    V a=module(g,0);
    if(fixed(a,kernel(a),orb[0][0]))return; // All powers would fix this coset.
    vector<M> pw={I,g};Tab<w,52> t(g);
    while(pw.back()!=I){
        M h;
        for(int j=0;j<52;j++)h[j]=t(pw.back()[j]);
        pw.push_back(h);assert(pw.size()<258);
    }
    int n=int(pw.size())-1;vector<Sig> inv(n+1);
    for(int d=1;d<n;d++)if(n%d==0){
        inv[d]={nullity(pw[d])};
        for(int h=0;h<2;h++){
            V v=module(pw[d],h);auto b=kernel(v);
            inv[d].push_back(b.size());
            for(auto& o:orb[h])inv[d].push_back(fixed(v,b,o));
        }
    }
    for(int k=1;k<n;k++){
        int d=gcd(k,n),o=n/d;
        if(inv[d][2]!=0)continue;
        Sig s={unsigned(o),charpoly(module(pw[k],0)),charpoly(module(pw[k],1))};
        for(int e=1;e<o;e++)if(o%e==0)
            s.insert(s.end(),inv[d*e].begin(),inv[d*e].end());
        cert.insert(s);
    }
}
int main(){
    for(int i=0;i<52;i++)I[i]=w(1)<<i;
    for(int a=0;a<48;a++)for(int j=0;j<52;j++){
        cin>>X[a][j];w v=X[a][j]^I[j];
        while(v){extras[a][j].push_back(__builtin_ctzll(v));v&=v-1;}
    }
    for(int& i:simple)cin>>i;for(int& i:pos)cin>>i;
    for(int h=0;h<2;h++){
        orb[h][0].build(h,1u<<24);orb[h][1].build(h,1);
        cout<<"module "<<h<<" orbit degrees "<<orb[h][0].pt.size()<<" "<<orb[h][1].pt.size()<<endl;
        assert(orb[h][0].pt.size()==69888);
    }
    struct Seed{M g;vector<int> pos;};vector<Seed> semi;
    for(int mask=1;mask<15;mask++){
        vector<int> gens;
        for(int j=0;j<8;j++)if(mask&(1<<(j/2)))gens.push_back(simple[j]);
        for(int z=0;z<80;z++){
            M g=I;for(int l=0;l<25+z%25;l++)g=append(g,gens[pick(gens.size())]);
            for(int l=0;l<6;l++)g=mul(g,g);
            if(g==I)continue;
            Seed s{g,{}};
            for(int a:pos)if(append(g,a)==mul(X[a],g))s.pos.push_back(a);
            if(!s.pos.empty())semi.push_back(s);
        }
    }
    auto start=chrono::steady_clock::now();int runs=0;
    for(;cert.size()<33;runs++){
        if(runs%128==0 && chrono::steady_clock::now()-start>chrono::seconds(184))break;
        M g=I;int mode=pick(6);
        if(mode<2){
            for(int j=0;j<70;j++)g=append(g,pick(48));
        }else if(mode==2){
            int mask=1+pick(14);
            vector<int> a;
            for(int j=0;j<8;j++)if(mask&(1<<(j/2)))a.push_back(simple[j]);
            for(int j=0;j<45;j++)g=append(g,a[pick(a.size())]);
        }else if(mode==3){
            int l=1+pick(25);
            for(int j=0;j<l;j++)g=append(g,pos[pick(24)]);
        }else{
            auto& s=semi[pick(semi.size())];g=s.g;
            int l=pick(2*s.pos.size()+1);
            for(int j=0;j<l;j++)g=append(g,s.pos[pick(s.pos.size())]);
        }
        inspect(g);
    }
    map<unsigned,int> counts;for(auto& s:cert)counts[s[0]]++;
    cout<<"words tested "<<runs<<"; provably distinct missed ambient classes "<<cert.size()<<endl;
    cout<<"(element order : number of distinct signatures)";
    for(auto kv:counts)cout<<" "<<kv.first<<":"<<kv.second;cout<<endl;
}
'''
with TemporaryDirectory(dir=".") as td:
    p = Path(td).resolve()
    (p/"classes.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17",str(p/"classes.cpp"),"-o",str(p/"classes")],check=True)
    subprocess.run([str(p/"classes")],input=" ".join(data),text=True,check=True,timeout=215)
```
