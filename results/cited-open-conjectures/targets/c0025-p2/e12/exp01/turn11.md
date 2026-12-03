```python
import shutil
import subprocess
import tempfile
from pathlib import Path
import numpy as np

# Reduce the remaining Omega_8^+(2) case to overgroups of explicit seeds.
# If 7 is absent, turn 10 gives 29/105. If 5 is absent, the classes of
# orders 5, 10 and 15 alone give 3*(1/300 + 1/20 + 1/15) = 9/25.
# Otherwise H contains <x,y> for a fixed seven x and some cyclic five <y>.

V = [v + ((v.bit_count() & 1) << 8) for v in range(256)]
F = [511 ^ (1 << j) for j in range(9)]
def packed(f):
    return sum((f(V[1 << j]) & 255) << (8*j) for j in range(8))
def coords(p):
    return packed(lambda v: sum(1 << p[j] for j in range(9) if (v >> j) & 1))
def model(s):
    cols = [int(s[i:i+3],16) for i in range(0,len(s),3)]
    def f(v):
        z = 0
        for j,c in enumerate(cols):
            if (v >> j) & 1:
                z ^= c
        return z
    return packed(f)
def refl(r,v):
    return v ^ (r if (r & v).bit_count() & 1 else 0)
g = [coords([1,2,0,3,4,5,6,7,8]), coords([1,2,3,4,5,6,7,8,0]),
     packed(lambda v:refl(63,refl(3,v)))]
x = coords([0,1]+[2+(j+1)%7 for j in range(7)])
n = coords([1,0]+[2+(3*j)%7 for j in range(7)])
ys = [model(s) for s in ("1fe1fd1fb1f71df1bf17f0ff1ef",
                         "1c21c41c81d01c11bf17f0ff1e0",
                         "1c21c41c81d01c11bf0ff1e017f")]

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <map>
#include <unordered_set>
#include <vector>
using namespace std;
using M=uint64_t;
const M L=0x0101010101010101ULL, E=0x8040201008040201ULL;
const int G=174182400;
M gen[3], X, N, five[3];
inline int col(M a,int i){return (a>>(8*i))&255;}
inline int act(M a,int x){
    int z=0;
    while(x){int j=__builtin_ctz((unsigned)x); z^=col(a,j); x&=x-1;}
    return z;
}
inline M mul(M a,M b){
    M z=0;
    for(int i=0;i<8;i++) z^=((b>>i)&L)*((a>>(8*i))&255);
    return z;
}
M inv(M a){
    int u[8],v[8];
    for(int i=0;i<8;i++){u[i]=col(a,i);v[i]=1<<i;}
    for(int i=0;i<8;i++){
        int j=i;while(j<8 && !(u[j]&(1<<i)))j++;
        assert(j<8);swap(u[i],u[j]);swap(v[i],v[j]);
        for(int k=0;k<8;k++)if(k!=i && (u[k]&(1<<i))){u[k]^=u[i];v[k]^=v[i];}
    }
    M z=0;for(int i=0;i<8;i++)z|=M(v[i])<<(8*i);
    assert(mul(a,z)==E);return z;
}
M conj(M s,M a,M si){return mul(s,mul(a,si));}
M canon5(M a){
    M b=mul(a,a),c=mul(a,b),d=mul(a,c);
    return min(min(a,b),min(c,d));
}
int level(M a){return a==E?8:__builtin_ctzll(a^E)/8;}

struct Chain {
    M t[8][256],u[8][256];
    vector<int> pts[8];
    vector<M> gs,gi;
    vector<int> lv;
    int order;
    void append(M a){assert(a!=E);gs.push_back(a);gi.push_back(inv(a));lv.push_back(level(a));}
    void build(){
        uint64_t sz=1;
        for(int i=0;i<8;i++){
            fill(begin(u[i]),end(u[i]),0);
            auto &o=pts[i];o.clear();int b=1<<i;o.push_back(b);t[i][b]=u[i][b]=E;
            for(size_t j=0;j<o.size();j++)for(size_t k=0;k<gs.size();k++)if(lv[k]>=i){
                int f=o[j],h=act(gs[k],f);
                if(!u[i][h]){
                    t[i][h]=mul(gs[k],t[i][f]);u[i][h]=mul(u[i][f],gi[k]);o.push_back(h);
                }
            }
            sz*=o.size();
        }
        assert(sz<=G);order=int(sz);
    }
    M sift(M a,int i=0) const {
        while(a!=E){
            int k=level(a);assert(k>=i);
            M s=u[k][col(a,k)];
            if(!s)return a;
            a=mul(s,a);i=k+1;
        }
        return E;
    }
    Chain(M a,M b){
        append(a);append(b);
        for(;;){
            build();
            // The product is already a lower bound before Schreier completion.
            if(order==G)break;
            M residue=E;
            for(int i=6;i>=0 && residue==E;i--){
                for(int f:pts[i]){
                    for(size_t k=0;k<gs.size();k++)if(lv[k]>=i){
                        int h=act(gs[k],f);
                        M word=mul(gs[k],t[i][f]);
                        if(word!=t[i][h]){
                            residue=sift(mul(u[i][h],word),i+1);
                            if(residue!=E)break;
                        }
                    }
                    if(residue!=E)break;
                }
            }
            if(residue==E)break;
            assert(gs.size()<100);append(residue);
        }
        assert(G%order==0);
    }
};
struct Pair{int ord,kind,weight;M y;};
struct Seed{int ord;M y;vector<M> ys;int covered;};
int main(){
    for(M &a:gen)cin>>a;
    cin>>X>>N;for(M &a:five)cin>>a;
    vector<M> norm={E};unordered_set<M> nk={E};
    for(size_t j=0;j<norm.size();j++)for(M g:{X,N}){
        M z=mul(g,norm[j]);if(nk.insert(z).second)norm.push_back(z);
    }
    unordered_set<M> xp;
    M z=E;for(int i=0;i<7;i++){xp.insert(z);z=mul(X,z);}
    assert(z==E && xp.size()==7 && norm.size()==42);
    for(M a:norm)assert(xp.count(conj(a,X,inv(a))));
    // All nonidentity sevens form one class and |C_G(x)|=7 (turn 1),
    // so this order-42 group is the entire normalizer.
    M gi[3];for(int i=0;i<3;i++)gi[i]=inv(gen[i]);
    vector<Pair> proper;
    unordered_set<M> prior;
    for(int kind=0;kind<3;kind++){
        M y=five[kind];
        assert(y!=E && mul(y,mul(mul(y,y),mul(y,y)))==E);
        vector<M> o={canon5(y)};unordered_set<M> all={o[0]};
        for(size_t j=0;j<o.size();j++)for(int k=0;k<3;k++){
            M w=canon5(conj(gen[k],o[j],gi[k]));
            if(all.insert(w).second)o.push_back(w);
        }
        assert(o.size()==G/300/4);
        for(M a:o)assert(prior.insert(a).second);
        sort(o.begin(),o.end());
        map<int,pair<int,int>> hist;int sum=0;
        for(M a:o)if(all.count(a)){
            int weight=0;
            for(M s:norm)weight+=all.erase(canon5(conj(s,a,inv(s))));
            assert(weight && 42%weight==0);
            Chain K(X,a);
            auto &v=hist[K.order];v.first++;v.second+=weight;sum+=weight;
            if(K.order<G)proper.push_back({K.order,kind,weight,a});
        }
        assert(all.empty() && sum==145152);
        printf("Five class %d: |<x,y>| : N7-orbits : cyclic fives\n",kind);
        for(auto q:hist)printf("%d %d %d\n",q.first,q.second.first,q.second.second);
        fflush(stdout);
    }
    // Every already found seed contains X. If a conjugate of that seed is
    // inside K, Sylow conjugacy in K puts its seven back at <X>, so checking
    // just the 42 normalizer conjugates suffices.
    sort(proper.begin(),proper.end(),[](Pair a,Pair b){
        return a.ord!=b.ord?a.ord<b.ord:a.y<b.y;
    });
    vector<Seed> seeds;
    for(auto p:proper){
        Chain K(X,p.y);assert(K.order==p.ord);
        bool covered=false;
        for(auto &s:seeds)if(K.order%s.ord==0){
            for(M b:s.ys)if(K.sift(b)==E){
                s.covered+=p.weight;covered=true;break;
            }
            if(covered)break;
        }
        if(!covered){
            unordered_set<M> images;
            for(M a:norm)images.insert(canon5(conj(a,p.y,inv(a))));
            seeds.push_back({p.ord,p.y,vector<M>(images.begin(),images.end()),p.weight});
        }
    }
    printf("Minimal seeds for ALL proper subgroups containing 5 and 7: %zu\n",seeds.size());
    for(auto s:seeds){
        printf("order %d index %d y %016llx columns",s.ord,G/s.ord,(unsigned long long)s.y);
        for(int i=0;i<8;i++)printf(" %d",col(s.y,i));
        printf(" covered_cyclic_partners %d\n",s.covered);
    }
}
'''
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if cc is None:
    print("C++ compiler unavailable; pair classification not computed.")
else:
    with tempfile.TemporaryDirectory() as td:
        cpp, exe = Path(td)/"pairs.cpp", Path(td)/"pairs"
        cpp.write_text(src)
        subprocess.run([cc,"-std=c++17","-O3",str(cpp),"-o",str(exe)],check=True)
        try:
            subprocess.run([str(exe)],input=" ".join(map(str,g+[x,n]+ys))+"\n",
                           text=True,check=True,timeout=275)
        except subprocess.TimeoutExpired:
            print("Time limit; only the fully printed class histograms are certified.")
```
