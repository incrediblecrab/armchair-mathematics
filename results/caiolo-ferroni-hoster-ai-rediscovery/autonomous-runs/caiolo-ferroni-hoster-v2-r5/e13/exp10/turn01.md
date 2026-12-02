```python
import shutil
import subprocess
import tempfile
from pathlib import Path
from math import comb
import sympy as sp

src = r"""
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;
using Mask = uint64_t;
using Wide = __int128;
constexpr int N=11, K=12, GROUPS=23;
const int U[K]={0,2, 0,3,4,5, 0,6,7,8,9,10};
const int V[K]={2,1, 3,4,5,1, 6,7,8,9,10,1};
const int line[K]={1,1, 2,2,2,2, 3,3,3,3,3,3};
int delta;

struct State {
    array<unsigned char,N> c{}, p{};
    State() { for(int i=0;i<N;i++) c[i]=i; }
    void kill(int a) {
        if(a!=N) for(int i=0;i<N;i++) if(c[i]==a) {c[i]=N; p[i]=0;}
    }
    void link(int e,int h) {
        int u=U[e],v=V[e],a=c[u],b=c[v];
        int shift=p[u]^p[v]^(h?line[e]:0)^(e==6?delta:0);
        if(a==N || b==N) {kill(a==N?b:a); return;}
        if(a==b) {if(shift) kill(a); return;}
        for(int i=0;i<N;i++) if(c[i]==b) {c[i]=a; p[i]^=shift;}
    }
    int rank() const {
        unsigned seen=0;
        for(int a:c) if(a!=N) seen |= 1U<<a;
        return N-__builtin_popcount(seen);
    }
    Mask closure() const {
        Mask m=0;
        for(int i=0;i<N;i++) if(c[i]==N) m |= Mask(1)<<(24+i);
        for(int e=0;e<K;e++) {
            int u=U[e],v=V[e];
            if(c[u]!=c[v]) continue;
            unsigned h=0;
            if(c[u]==N) h=3;
            else {
                int d=p[u]^p[v]^(e==6?delta:0);
                h=(d==0) | ((d==line[e])<<1);
            }
            m |= Mask(h)<<(2*e);
        }
        return m;
    }
};

// Vertex switchings fixing both terminals flip precisely the even subsets
// on each path. On a path with a nonsingleton step, singleton flips are free.
const Mask even=0x555555, paths[3]={0x5,0x550,0x555000};
Mask orbit(Mask m,int &logsize) {
    Mask l=m&even,h=(m>>1)&even,s=l^h;
    Mask key=(m&~Mask(0xffffff)) | (l|h) | ((l&h)<<1);
    logsize=__builtin_popcountll(s);
    for(Mask path:paths) if((s&path)==path) {
        logsize--;
        if(__builtin_parityll(h&path)) key ^= 3*(path&-path);
    }
    return key;
}
void number(Wide a) {
    if(a<0) {cout<<'-'; a=-a;}
    if(a>=10) number(a/10);
    cout<<int(a%10);
}
struct Node {State st; Mask mask; int rank;};
void test(int d) {
    delta=d;
    int balanced=0;
    for(int bits=0;bits<4096;bits++) {
        State t;
        for(int e=0;e<K;e++) t.link(e,(bits>>e)&1);
        balanced+=t.rank()==10;
    }
    assert(balanced==(d?0:512));
    vector<Node> nodes;
    unordered_map<Mask,int> index;
    vector<pair<int,int>> arcs[GROUPS][N+1];
    array<int64_t,N+1> flatcount{};
    auto insert=[&](const State &t,Mask m) {
        int ls;
        Mask key=orbit(m,ls);
        auto res=index.emplace(key,int(nodes.size()));
        if(res.second) {
            int r=t.rank(); nodes.push_back({t,m,r});
            flatcount[r]+=int64_t(1)<<ls;
        }
        return res.first->second;
    };
    insert(State(),0);
    for(size_t i=0;i<nodes.size();i++) {
        Node f=nodes[i];
        for(int g=0;g<GROUPS;g++) {
            int first=g<K?2*g:24+g-K, full=g<K?3:1;
            int missing=full^int((f.mask>>first)&full);
            Mask seen[3]; int used=0;
            for(int sub=missing;sub;sub=(sub-1)&missing) {
                State t=f.st;
                if(g>=K) t.kill(t.c[g-K]);
                else {
                    if(sub&1) t.link(g,0);
                    if(sub&2) t.link(g,1);
                }
                Mask m=t.closure();
                assert((m&f.mask)==f.mask && m!=f.mask);
                if((m^f.mask)&((Mask(1)<<first)-1)) continue;
                bool duplicate=false;
                for(int j=0;j<used;j++) duplicate |= seen[j]==m;
                if(duplicate) continue;
                seen[used++]=m;
                int dest=insert(t,m);
                arcs[g][f.rank].emplace_back(int(i),dest);
            }
        }
    }
    // B H = Z, B_j=(-1)^j(1+...+x^j), Z_j=(-x)^j.
    // The unique rising chain in each interval splits into successive
    // gain-pair/pin blocks. Thus the block transforms implement zeta,
    // counting distinct actual targets even when their orbits coincide.
    using Poly=array<Wide,N+1>;
    vector<Poly> H(nodes.size()), W(nodes.size());
    for(size_t i=0;i<nodes.size();i++) {
        int k=N-nodes[i].rank;
        H[i][k]=(k%2?-1:1);
    }
    for(int q=N;q>0;q--) {
        for(size_t i=0;i<nodes.size();i++)
            W[i]=nodes[i].rank==q?H[i]:Poly{};
        for(int g=GROUPS-1;g>=0;g--)
            for(int p=0;p<q;p++)
                for(auto [i,j]:arcs[g][p])
                    for(int k=0;k<=N-q;k++) W[i][k]+=W[j][k];
        for(size_t i=0;i<nodes.size();i++) {
            int gap=q-nodes[i].rank;
            if(gap<=0) continue;
            for(int k=0;k<=N-q;k++) {
                Wide v=(gap%2?W[i][k]:-W[i][k]);
                for(int j=0;j<=gap;j++) H[i][k+j]+=v;
            }
        }
    }
    cout<<"delta "<<d<<" balanced "<<balanced<<" orbits "<<nodes.size()<<"\nflats";
    for(auto n:flatcount) cout<<" "<<n;
    cout<<"\nH";
    for(Wide v:H[0]) {cout<<" "; number(v);}
    cout<<endl;
}
int main() {test(0);test(1);}
"""
compiler = next((c for c in ("c++", "g++", "clang++") if shutil.which(c)), None)
if compiler is None:
    print("No C++ compiler; use a vectorized Python backend next.")
else:
    with tempfile.TemporaryDirectory() as td:
        cpp, exe = Path(td)/"theta.cpp", Path(td)/"theta"
        cpp.write_text(src)
        subprocess.run([compiler, "-O3", "-std=c++17", str(cpp), "-o", str(exe)], check=True)
        output = subprocess.check_output([str(exe)], text=True, timeout=260)
    print(output, end="")
    t = sp.symbols("t")
    for row in output.splitlines():
        if not row.startswith("H "):
            continue
        *h, cancelled = map(int, row.split()[1:])
        assert cancelled == 0 and h == h[::-1] and len(h) == 11
        g = []
        for j in range(6):
            g.append(h[j] - sum(g[i]*comb(10-2*i, j-i) for i in range(j)))
        P = sp.Poly.from_list(g[::-1], t, domain=sp.QQ)
        Q = P.sqf_part()
        sturm = Q.sturm()
        def variations(values):
            signs = [sp.sign(v) for v in values if v]
            return sum(a != b for a,b in zip(signs, signs[1:]))
        vm = variations([f.LC()*(-1)**f.degree() for f in sturm])
        vz = variations([f.eval(0) for f in sturm])
        print("gamma", g, "squarefree degree", Q.degree(), "Sturm(-inf,0)", (vm,vz))
        print("scaled separator values",
              [int(b**5*P.eval(-sp.Rational(1,b))) for b in (1,2,10,59)])
```
