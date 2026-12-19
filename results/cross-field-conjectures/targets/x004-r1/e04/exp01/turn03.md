```python
import os, shutil, subprocess, tempfile

src = r"""
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using U = uint64_t;

struct State { U a,b; };
struct Node { State s; int height; };
std::vector<Node> nodes;
std::vector<unsigned> stamp(256), slot(256);
unsigned epoch=0;
size_t bucket(State s) {
    U x=s.a*0x9e3779b97f4a7c15ULL+s.b;
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    return (x^(x>>27)) & (slot.size()-1);
}
size_t locate(State s) {
    size_t k=bucket(s);
    while (stamp[k]==epoch) {
        State v=nodes[slot[k]].s;
        if (v.a==s.a && v.b==s.b) break;
        k=(k+1)&(slot.size()-1);
    }
    return k;
}
void expand() {
    slot.resize(2*slot.size());
    stamp.assign(slot.size(),0);
    for (unsigned j=0;j<nodes.size();++j) {
        size_t k=locate(nodes[j].s);
        stamp[k]=epoch; slot[k]=j;
    }
}

int m,truth[16],split,mask;
unsigned cv[2][256];
int path[4096], deepest, largest;
U V,E,counts[16];
std::vector<int> deeptruth,bigtruth;

U pack(const int *r) {
    U v=0;
    for (int j=m;j--;) v=(v<<4)|r[j];
    return v;
}
unsigned rr(State s) {
    U w[]={s.a,s.b};
    unsigned taken=0,first=0;
    for (int t=0;t<m;++t) {
        U &p=w[t&1];
        unsigned b;
        while ((b=1u<<(p&15))&taken) p>>=4;
        taken|=b; p>>=4;
        if (!(t&1)) first|=b;
    }
    return first;
}
bool possible(unsigned old,unsigned now,int i) {
    unsigned g=now&~old,l=old&~now;
    if (i) {
        std::swap(g,l);
        g=cv[0][g&mask]|cv[1][g>>split];
        l=cv[0][l&mask]|cv[1][l>>split];
    }
    // Some true-rank prefix must gain an item. Equivalently, for some
    // k, the kth gained item ranks above the kth lost item.
    while (g) {
        if ((g&-g)<(l&-l)) return true;
        g&=g-1; l&=l-1;
    }
    return false;
}
int dfs(State s,int depth) {
    size_t k=locate(s);
    if (stamp[k]==epoch) {
        int h=nodes[slot[k]].height;
        if (h>=0) return h;
        std::cout<<"LOOP m="<<m<<" truth2 (zero-based items):";
        for (int j=0;j<m;++j) std::cout<<' '<<truth[j];
        std::cout<<" repeat_index="<<-1-h<<" moves (one-based mover,cut):";
        for (int j=0;j<depth;++j)
            std::cout<<" ("<<1+path[j]/16<<","<<1+path[j]%16<<")";
        std::cout<<std::endl;
        std::exit(0);
    }
    if (2*nodes.size()>=slot.size()) { expand(); k=locate(s); }
    unsigned id=nodes.size();
    stamp[k]=epoch; slot[k]=id;
    nodes.push_back({s,-1-depth});
    struct Cut { int i,j; U delta; };
    Cut cuts[16];
    int nc=0,pos[2]={};
    U w[]={s.a,s.b};
    unsigned taken=0,old=0;
    for (int t=0;t<m;++t) {
        int i=t&1;
        while (taken&(1u<<(w[i]&15))) { w[i]>>=4; ++pos[i]; }
        unsigned x=w[i]&15;
        if (pos[i]+1<m) {
            unsigned y=(w[i]>>4)&15;
            if (!(taken&(1u<<y))) {
                U z=w[1-i];
                while (taken&(1u<<(z&15))) z>>=4;
                // Otherwise the opponent takes the same third item, and
                // the mover takes the other of x,y at her next turn.
                if ((z&15)==x || (z&15)==y)
                    cuts[nc++]={i,pos[i],(U(x^y)*17)<<(4*pos[i])};
            }
        }
        w[i]>>=4; ++pos[i];
        taken|=1u<<x;
        if (!i) old|=1u<<x;
    }
    int h=0;
    for (int j=0;j<nc;++j) {
        auto [i,p,d]=cuts[j];
        State v=s;
        (i?v.b:v.a)^=d;
        unsigned now=rr(v);
        if (!possible(old,now,i)) continue;
        ++E; ++counts[__builtin_popcount(old&~now)];
        if (depth>=4096) std::abort();
        path[depth]=16*i+p;
        h=std::max(h,1+dfs(v,depth+1));
    }
    return nodes[id].height=h;
}
int main() {
    auto start=std::chrono::steady_clock::now();
    for (int size : {9,11}) {
        m=size; split=m/2; mask=(1<<split)-1;
        V=E=0; deepest=largest=-1;
        std::fill(counts,counts+16,0);
        for (int j=0;j<m;++j) truth[j]=j;
        U identity=pack(truth),roots=0;
        bool capped=false;
        do {
            unsigned rank[16];
            for (int j=0;j<m;++j) rank[truth[j]]=1u<<j;
            for (int b=0;b<2;++b) {
                int n=b?m-split:split;
                for (unsigned z=1;z<(1u<<n);++z)
                    cv[b][z]=cv[b][z&(z-1)]|rank[b*split+__builtin_ctz(z)];
            }
            nodes.clear(); ++epoch;
            int h=dfs({identity,pack(truth)},0);
            if (h>deepest) { deepest=h; deeptruth.assign(truth,truth+m); }
            if (int(nodes.size())>largest) {
                largest=nodes.size(); bigtruth.assign(truth,truth+m);
            }
            V+=nodes.size(); ++roots;
            if (roots%10000==0 &&
                std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()>274) {
                capped=true; break;
            }
        } while (std::next_permutation(truth,truth+m));
        std::cout<<(capped?"PARTIAL":"EXHAUSTIVE")<<" m="<<m<<" roots="<<roots
                 <<" V="<<V<<" E="<<E<<" loops=0 longest="<<deepest<<" truth2=";
        for (int x:deeptruth) std::cout<<x<<',';
        std::cout<<" largest="<<largest<<" truth2=";
        for (int x:bigtruth) std::cout<<x<<',';
        std::cout<<" edges_by_number_of_items_gained:";
        for (int j=1;j<=m/2+1;++j) if (counts[j]) std::cout<<" "<<j<<":"<<counts[j];
        std::cout<<" elapsed="
                 <<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()
                 <<std::endl;
        if (m==9 && (V!=3480521 || E!=4303372 || deepest!=35 || largest!=837))
            return 2;
    }
}
"""
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
with tempfile.TemporaryDirectory() as d:
    exe = os.path.join(d, "cutsearch")
    subprocess.run([cc, "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
                   input=src, text=True, check=True)
    subprocess.run([exe], check=True)
```
