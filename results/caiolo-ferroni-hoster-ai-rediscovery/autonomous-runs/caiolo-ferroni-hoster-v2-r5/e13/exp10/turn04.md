```python
from collections import Counter
from itertools import product
from math import comb
from pathlib import Path
import shutil
import subprocess
import tempfile
import sympy as sp

# For the same two theta layouts, test whether the root certificate holds
# throughout a box containing EVERY possible balance profile, not just
# the profiles realized by the named groups.
src = r"""
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;
using Mask=uint64_t;
using Wide=__int128;
constexpr int N=11,K=12,J=23;
const int U[]={0,2,0,3,4,5,0,6,7,8,9,10};
const int V[]={2,1,3,4,5,1,6,7,8,9,10,1};
int line[K],delta;
struct State {
    array<unsigned char,N> c{},p{};
    State(){for(int i=0;i<N;i++) c[i]=i;}
    void kill(int a) {
        if(a!=N) for(int i=0;i<N;i++) if(c[i]==a) {c[i]=N;p[i]=0;}
    }
    void link(int e,int h) {
        int u=U[e],v=V[e],a=c[u],b=c[v];
        int s=p[u]^p[v]^(h?line[e]:0)^(e==6?delta:0);
        if(a==N || b==N) {kill(a==N?b:a);return;}
        if(a==b) {if(s) kill(a);return;}
        for(int i=0;i<N;i++) if(c[i]==b) {c[i]=a;p[i]^=s;}
    }
    int rank() const {
        unsigned seen=0;
        for(int a:c) if(a!=N) seen|=1U<<a;
        return N-__builtin_popcount(seen);
    }
    Mask closure() const {
        Mask m=0;
        for(int i=0;i<N;i++) if(c[i]==N) m|=Mask(1)<<(24+i);
        for(int e=0;e<K;e++) {
            int u=U[e],v=V[e];
            if(c[u]!=c[v]) continue;
            unsigned h=3;
            if(c[u]!=N) {
                int s=p[u]^p[v]^(e==6?delta:0);
                h=(s==0)|((s==line[e])<<1);
            }
            m|=Mask(h)<<(2*e);
        }
        return m;
    }
};
Mask key(Mask m) {
    constexpr Mask even=0x555555,paths[]={0x5,0x550,0x555000};
    Mask l=m&even,h=(m>>1)&even,s=l^h;
    Mask z=(m&~Mask(0xffffff))|(l|h)|((l&h)<<1);
    for(Mask path:paths) if((s&path)==path && __builtin_parityll(h&path))
        z^=3*(path&-path);
    return z;
}
struct Node {State st;Mask m;int r;};
void test(int a,int b,int c,int shift) {
    for(int e=0;e<K;e++) line[e]=e<2?a:e<6?b:c;
    delta=shift;
    unordered_map<Mask,int> ix;
    vector<Node> nodes;
    vector<pair<int,int>> arcs[J][N+1];
    auto insert=[&](const State &t,Mask m) {
        auto z=ix.emplace(key(m),int(nodes.size()));
        if(z.second) nodes.push_back({t,m,t.rank()});
        return z.first->second;
    };
    insert(State(),0);
    for(size_t i=0;i<nodes.size();i++) {
        Node f=nodes[i];
        for(int g=0;g<J;g++) {
            int j=g<K?2*g:24+g-K,full=g<K?3:1;
            int missing=full^int((f.m>>j)&full);
            Mask seen[3];int used=0;
            for(int sub=missing;sub;sub=(sub-1)&missing) {
                State t=f.st;
                if(g>=K) t.kill(t.c[g-K]);
                else {
                    if(sub&1) t.link(g,0);
                    if(sub&2) t.link(g,1);
                }
                Mask m=t.closure();
                assert((m&f.m)==f.m && m!=f.m);
                if((m^f.m)&((Mask(1)<<j)-1)) continue;
                bool dup=false;
                for(int l=0;l<used;l++) dup|=seen[l]==m;
                if(dup) continue;
                seen[used++]=m;
                arcs[g][f.r].emplace_back(int(i),insert(t,m));
            }
        }
    }
    using P=array<Wide,6>;
    vector<P> h(nodes.size()),w(nodes.size());
    for(size_t i=0;i<nodes.size();i++) {
        int k=N-nodes[i].r;
        if(k<=5) h[i][k]=(k%2?-1:1);
    }
    for(int q=N;q>0;q--) {
        int kmax=min(5,N-q);
        for(size_t i=0;i<nodes.size();i++) w[i]=nodes[i].r==q?h[i]:P{};
        for(int g=J-1;g>=0;g--) for(int r=0;r<q;r++)
            for(auto [i,j]:arcs[g][r])
                for(int k=0;k<=kmax;k++) w[i][k]+=w[j][k];
        for(size_t i=0;i<nodes.size();i++) {
            int gap=q-nodes[i].r;
            if(gap<=0) continue;
            for(int k=0;k<=kmax;k++) {
                Wide v=gap%2?w[i][k]:-w[i][k];
                for(int l=0;l<=gap && k+l<=5;l++) h[i][k+l]+=v;
            }
        }
    }
    cout<<a<<" "<<b<<" "<<c<<" "<<shift;
    for(Wide v:h[0]) {assert(v>=0 && v<((Wide)1<<62));cout<<" "<<(long long)v;}
    cout<<endl;
}
int main() {
    test(1,2,3,0);test(1,2,3,1);
    test(1,1,3,0);test(1,2,1,0);test(1,2,2,0);
    test(1,1,1,0);test(2,2,2,1);
}
"""

def profile(lines, shift):
    ds = []
    for i, (n, line) in enumerate(zip((2,4,6), lines)):
        d = Counter()
        for bits in range(1 << n):
            total = (line if bits.bit_count() % 2 else 0) ^ (shift if i == 2 else 0)
            d[total] += 1
        ds.append(d)
    a,b,c = ds
    return (1, *(sum(n*y[k] for k,n in x.items()) for x,y in ((a,b),(a,c),(b,c))),
            sum(n*b[k]*c[k] for k,n in a.items()))

xrows, yrows = [], []
compiler = next(c for c in ("c++","g++","clang++") if shutil.which(c))
with tempfile.TemporaryDirectory() as td:
    cpp, exe = Path(td)/"test.cpp", Path(td)/"test"
    cpp.write_text(src)
    subprocess.run([compiler,"-O3","-std=c++17",str(cpp),"-o",str(exe)],check=True)
    for row in subprocess.check_output([str(exe)],text=True,timeout=240).splitlines():
        a,b,c,s,*h = map(int,row.split())
        z = profile((a,b,c),s)
        g = []
        for j in range(6):
            g.append(h[j]-sum(g[i]*comb(10-2*i,j-i) for i in range(j)))
        xrows.append(z); yrows.append(g)
        print("all pins", (a,b,c), s, "profile", z[1:], "gamma",g)

X,Y = sp.Matrix(xrows),sp.Matrix(yrows)
ca = X[:5,:].inv()*Y[:5,:]
assert X*ca == Y
assert yrows[0] == [447457,299653858,11388391496,73450576400,89694920000,10518407168]
assert yrows[1] == [446945,297816290,11247711304,72036923920,87286684992,10147823616]
print("all pins coefficient rows")
for r in ca.tolist():
    print(r)

cd = sp.Matrix([
[21737,21159608,942294572,6755708609,8958354399,1125728381,14874,13350557,578667752,4080012109,5343105748,664623113],
[-107,-185858,-10200352,-82718045,-119745572,-16116914,-34,-44191,-2377891,-19679284,-29355654,-4081140],
[-26,-50335,-3063325,-26648501,-40672044,-5712695,-13,-18418,-1047233,-9055935,-14025833,-2015335],
[-4,-8068,-529616,-4971972,-8127908,-1213084,-3,-5057,-314038,-2898432,-4741888,-715520],
[1,3589,274766,2761040,4703584,723796,0,18,7960,170686,466734,101042]])

# Each path has at least one doubled step with distinct gains. Fix all
# choices except at that step: the two totals differ, even in a nonabelian
# group. Thus no total has mass >1/2, each pair-match probability is <=1/2,
# and the triple-match probability is <=1/4 by independence between paths.
for name,C,limits in [
    ("all pins",ca,(32,128,512,1024)),
    ("one pin primal",cd[:,:6],(16,32,64,128)),
    ("one pin dual",cd[:,6:],(16,32,64,128))]:
    rows = []
    for z in product(*[(0,u) for u in limits]):
        g = list(sp.Matrix([[1,*z]])*C)
        vals = [g[5]]
        for k,b in enumerate((1,2,10,59)):
            vals.append((-1)**k*sum(g[i]*(-1)**i*b**(5-i) for i in range(6)))
        vals.append(g[0])
        rows.append((vals,z))
    mins = [min((v[i],z) for v,z in rows) for i in range(6)]
    print(name, "box extrema (positive leading, four signed cuts, positive constant)")
    for val,z in mins:
        print(val, "at",z)
    print("full box certified",all(val>0 for val,z in mins))
```
