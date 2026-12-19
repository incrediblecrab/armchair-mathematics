```python
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using U = uint64_t;
using Lab = array<int64_t,3>;
using Row = array<U,7>;
using Clock = chrono::steady_clock;
double elapsed(Clock::time_point t) { return chrono::duration<double>(Clock::now()-t).count(); }
struct Hash {
    size_t operator()(const Lab& a) const {
        U h = 0;
        for (auto x:a) h = (h ^ U(x))*0x9e3779b185ebca87ULL + (h>>23);
        return h ^ (h>>32);
    }
};
struct Group {
    vector<array<int,3>> R{{-1,-1,-1}};
    vector<int> parent{-1}, edge;
    vector<uint32_t> off{0};
    vector<uint8_t> gen{3}, len{0}, nc{0};
    vector<Lab> frontier{{1,1,1}};
    int lo=0;

    void extend(int k) {
        int hi=parent.size();
        unordered_map<Lab,int,Hash> next;
        vector<Lab> labels;
        for(int v=lo;v<hi;++v) {
            auto m=frontier[v-lo];
            for(auto a:m) assert(a > -(int64_t(1)<<59) && a < (int64_t(1)<<59) && a!=0);
            for(int s=0;s<3;++s) {
                if(m[s]<0) { assert(R[v][s]>=0); continue; }
                Lab n=m;
                n[s]=-n[s];
                if(s==0) n[1]+=2*m[0];
                if(s==1) { n[0]+=m[1]; n[2]+=3*m[1]; }
                if(s==2) n[1]+=m[2];
                int id=parent.size();
                auto p=next.emplace(n,id);
                int u=p.first->second;
                if(p.second) {
                    labels.push_back(n); parent.push_back(v); gen.push_back(s);
                    len.push_back(k); R.push_back({-1,-1,-1});
                }
                assert(R[u][s]<0 && R[v][s]<0);
                R[u][s]=v; R[v][s]=u;
            }
        }
        lo=hi; frontier.swap(labels);
        for(int v=hi;v<(int)parent.size();++v) {
            int p=parent[v], s=gen[v], ends[64];
            ends[0]=p;
            for(int j=0;j<k-1;++j) ends[j+1]=R[edge[off[p]+j]][s];
            sort(ends,ends+k,greater<int>());
            assert(ends[k-1]>=0 && ends[0]<hi && adjacent_find(ends,ends+k)==ends+k);
            int c=0;
            while(c<k && len[ends[c]]==k-1) ++c;
            assert(edge.size()+k<UINT32_MAX && c>0);
            nc.push_back(c); off.push_back(edge.size());
            edge.insert(edge.end(),ends,ends+k);
        }
    }

    int inverse(int v) const {
        int r=0;
        for(;v;v=parent[v]) { r=R[r][gen[v]]; assert(r>=0); }
        return r;
    }
    string word(int v) const {
        string w;
        for(;v;v=parent[v]) w.push_back("abc"[gen[v]]);
        reverse(w.begin(),w.end()); return w.empty()?"e":w;
    }
    void certificate(int w,int x) const {
        int k=len[w];
        vector<char> in(w+1), yc(w+1);
        vector<int> degree(w+1);
        vector<int> up;
        in[w]=1;
        for(int v=w;v>=0;--v) if(in[v]) {
            degree[v]+=len[v];
            for(int j=0;j<len[v];++j) {
                int u=edge[off[v]+j];
                if(j<nc[v]) in[u]=1;
                ++degree[u];
                if(u==x) { up.push_back(v); yc[v]=(j<nc[v]); }
            }
        }
        cout<<"HIT w "<<word(w)<<" length "<<k<<" size "<<count(in.begin(),in.end(),char(1))
            <<" x "<<word(x)<<" degree "<<degree[x]<<"\nall_up_at_x";
        assert(degree[x]==k);
        for(int v:up) { assert(degree[v]==k); cout<<" "<<word(v)<<":"<<degree[v]; }
        cout<<"\n";
        for(int z=0;z<=w;++z) if(in[z] && degree[z]>k)
            for(int j=0;j<len[z];++j) {
                int y=edge[off[z]+j];
                if(yc[y]) {
                    cout<<"y "<<word(y)<<" degree "<<degree[y]<<" z "<<word(z)
                        <<" degree "<<degree[z]<<endl;
                    exit(0);
                }
            }
        abort();
    }
};

struct Cell {
    U in=0, detector=0, above=0, poscover=0, Dcover=0;
    U bit[7]={};
    void add(U m) {
        for(int j=0;j<6 && m;++j) {
            U carry=m & bit[j];
            bit[j]^=m; m=carry;
        }
        bit[6]|=m; // sticky overflow: >=64 cannot equal a tested corank
    }
};
int pop(U m) { return __builtin_popcountll(m); }

int main() {
    Group g;
    Row total{};
    auto start=Clock::now();
    for(int k=0;k<=36;++k) {
        auto shellstart=Clock::now();
        if(k) g.extend(k);
        int n=g.parent.size();
        vector<int> tops;
        vector<char> twice;
        for(int w=g.lo;w<n;++w) {
            int iw=g.inverse(w);
            assert(iw>=g.lo && iw<n);
            if(iw<w) continue;
            tops.push_back(w); twice.push_back(iw!=w);
        }
        vector<Cell> a(n);
        Row row{};
        for(int first=0;first<(int)tops.size();first+=64) {
            int B=min(64,int(tops.size())-first);
            U dbl=0, affected=0;
            for(int b=0;b<B;++b) {
                U mask=U(1)<<b;
                a[tops[first+b]].in=mask;
                if(twice[first+b]) dbl|=mask;
            }
            auto weight=[&](U mask){return pop(mask)+pop(mask&dbl);};
            row[0]+=B+pop(dbl);
            for(int v=tops[first+B-1];v>=0;--v) {
                Cell &s=a[v];
                U m=s.in;
                if(!m) continue;
                int h=k-g.len[v];
                U eq=m & ~s.bit[6], less=0;
                for(int j=5;j>=0;--j) {
                    if((h>>j)&1) { less|=eq & ~s.bit[j]; eq&=s.bit[j]; }
                    else eq&=~s.bit[j];
                }
                assert(!less);
                U pos=m^eq, D=eq & s.detector, Uzero=eq^D;
                U hit=Uzero & s.Dcover;
                if(hit) g.certificate(tops[first+__builtin_ctzll(hit)],v);
                U bp=eq & s.above, closure=pos|s.above;
                assert(!(D & ~bp));
                row[1]+=weight(m); row[2]+=weight(eq); row[3]+=weight(bp);
                row[4]+=weight(bp & ~s.poscover); row[6]+=weight(bp & Uzero);
                affected|=bp;
                auto o=g.off[v];
                for(int j=0;j<g.len[v];++j) {
                    Cell &t=a[g.edge[o+j]];
                    t.add(m); t.detector|=pos;
                    if(j<g.nc[v]) {
                        t.in|=m; t.above|=closure; t.poscover|=pos; t.Dcover|=D;
                    }
                }
                s=Cell{};
            }
            row[5]+=weight(affected);
            if(elapsed(start)>245 && first+B<(int)tops.size()) {
                cout<<"stopped inside shell "<<k<<"; previous totals are complete"<<endl;
                return 0;
            }
        }
        assert(row[0]==U(n-g.lo) && !row[6]);
        for(int j=0;j<7;++j) total[j]+=row[j];
        if(k==24) assert((total==Row{23373,50034819,18540689,35712,0,1046,0}));
        if(k==16 || k>=24) {
            cout<<"shell "<<k; for(auto z:row) cout<<" "<<z;
            cout<<"\ntotal "<<k; for(auto z:total) cout<<" "<<z;
            cout<<" elapsed "<<elapsed(start)<<endl;
        }
        if(k>=25 && elapsed(start)+1.85*elapsed(shellstart)>245) break;
    }
}
'''
compiler = next((p for name in ("c++", "g++", "clang++") if (p := shutil.which(name))), None)
if compiler:
    with tempfile.TemporaryDirectory() as td:
        cpp, exe = Path(td)/"lookup.cpp", Path(td)/"lookup"
        cpp.write_text(src)
        subprocess.run([compiler, "-std=c++17", "-O3", "-march=native", str(cpp), "-o", str(exe)], check=True)
        print("columns: tops, interval pairs, zeros, zeros below positivity, without positive cover, affected tops, undetected", flush=True)
        subprocess.run([str(exe)], check=True)
elif "search" in globals():
    search.run(33, seconds=235)
else:
    print("No native compiler or previous Python state; last completed shell remains 24.")
```
