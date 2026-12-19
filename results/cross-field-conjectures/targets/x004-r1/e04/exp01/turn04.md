```python
import os, shutil, subprocess, tempfile

# Both the 9- and 11-item roots with the largest reachable graphs had
# just one ascent in truth2. Exhaust that family on larger masked cores.
source = r"""
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using U = uint64_t;
struct S { U a,b; };
struct Node { S s; int h; };
std::vector<Node> nodes;
std::vector<unsigned> stamps(256), slots(256);
unsigned epoch=0;
int m,truth[16],split,mask;
unsigned cv[2][256];
std::vector<int> path;
U V,E,multi;
int largest,longest;

size_t locate(S s) {
    U x=s.a*0x9e3779b97f4a7c15ULL+s.b;
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    size_t k=(x^(x>>27))&(slots.size()-1);
    while (stamps[k]==epoch) {
        S q=nodes[slots[k]].s;
        if (q.a==s.a && q.b==s.b) break;
        k=(k+1)&(slots.size()-1);
    }
    return k;
}
void expand() {
    slots.resize(2*slots.size()); stamps.assign(slots.size(),0);
    for (unsigned j=0;j<nodes.size();++j) {
        size_t k=locate(nodes[j].s);
        stamps[k]=epoch; slots[k]=j;
    }
}
U pack(const int *r) {
    U v=0;
    for (int j=m;j--;) v=(v<<4)|r[j];
    return v;
}
unsigned rr(S s) {
    U w[]={s.a,s.b};
    unsigned taken=0,first=0;
    for (int t=0;t<m;++t) {
        U &p=w[t&1];
        unsigned b;
        while ((b=1u<<(p&15))&taken) p>>=4;
        p>>=4; taken|=b;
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
    while (g) {
        if ((g&-g)<(l&-l)) return true;
        g&=g-1; l&=l-1;
    }
    return false;
}
int dfs(S s) {
    size_t k=locate(s);
    if (stamps[k]==epoch) {
        int h=nodes[slots[k]].h;
        if (h>=0) return h;
        std::cout<<"LOOP m="<<m<<" truth2 (zero-based):";
        for (int j=0;j<m;++j) std::cout<<' '<<truth[j];
        std::cout<<" repeat_index="<<-1-h<<" moves (one-based mover,cut):";
        for (int p:path) std::cout<<" ("<<1+p/16<<","<<1+p%16<<")";
        std::cout<<std::endl;
        std::exit(0);
    }
    if (2*nodes.size()>=slots.size()) { expand(); k=locate(s); }
    unsigned id=nodes.size();
    stamps[k]=epoch; slots[k]=id; nodes.push_back({s,-1-int(path.size())});

    struct Cut { int i,p; U delta; };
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
                if ((z&15)==x || (z&15)==y)
                    cuts[nc++]={i,pos[i],(U(x^y)*17)<<(4*pos[i])};
            }
        }
        w[i]>>=4; ++pos[i]; taken|=1u<<x;
        if (!i) old|=1u<<x;
    }
    int h=0;
    for (int j=0;j<nc;++j) {
        auto [i,p,d]=cuts[j];
        S v=s; (i?v.b:v.a)^=d;
        unsigned now=rr(v);
        if (!possible(old,now,i)) continue;
        ++E;
        unsigned g=now&~old;
        if (g&(g-1)) ++multi;
        path.push_back(16*i+p);
        h=std::max(h,1+dfs(v));
        path.pop_back();
    }
    return nodes[id].h=h;
}
int main() {
    auto start=std::chrono::steady_clock::now();
    for (m=11;m<=16;++m) {
        split=m/2; mask=(1<<split)-1;
        int identity[16]; for (int j=0;j<m;++j) identity[j]=j;
        U a=pack(identity);
        unsigned full=(1u<<m)-1, roots=0, last=0;
        V=E=multi=0; longest=largest=0;
        for (unsigned s=1;s<=full;++s) {
            unsigned rest=full^s;
            if (rest && __builtin_ctz(s)>31-__builtin_clz(rest)) continue;
            int n=0;
            for (unsigned z:{s,rest}) for (int j=m;j--;)
                if (z&(1u<<j)) truth[n++]=j;
            unsigned ranks[16];
            for (int j=0;j<m;++j) ranks[truth[j]]=1u<<j;
            for (int b=0;b<2;++b) {
                unsigned lim=1u<<(b?m-split:split);
                for (unsigned z=1;z<lim;++z)
                    cv[b][z]=cv[b][z&(z-1)]|ranks[b*split+__builtin_ctz(z)];
            }
            nodes.clear(); ++epoch;
            longest=std::max(longest,dfs({a,pack(truth)}));
            largest=std::max(largest,int(nodes.size()));
            V+=nodes.size(); ++roots; last=s;
            if (roots%64==0 &&
                std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()>263)
                break;
        }
        bool complete=roots==full+1-m;
        std::cout<<(complete?"EXHAUSTIVE_FAMILY":"PARTIAL_FAMILY")
                 <<" m="<<m<<" roots="<<roots<<" last_subset="<<last
                 <<" V="<<V<<" E="<<E<<" loops=0 longest="<<longest
                 <<" largest="<<largest<<" multi_exchange_edges="<<multi
                 <<" elapsed="<<std::chrono::duration<double>(
                     std::chrono::steady_clock::now()-start).count()<<std::endl;
        if (m==11 && largest!=7578) return 2;
        if (!complete) break;
    }
}
"""
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
with tempfile.TemporaryDirectory() as d:
    exe = os.path.join(d, "descending_runs")
    subprocess.run([cc, "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
                   input=source, text=True, check=True)
    subprocess.run([exe], check=True)
```
