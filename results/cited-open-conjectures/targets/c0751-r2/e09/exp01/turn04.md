```python
from pathlib import Path
import tempfile, subprocess

# Self-contained: do not assume artifacts survive between sandbox runs.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;

using V=array<int64_t,6>; // five numerators, then the common positive denominator
using P=vector<V>;
int k, lastpt[66], c[66][6];
string w;
set<P> seen;
array<int64_t,6> nodes{}, grand{};
int64_t hits, kept, allhits, allkept;

int tight(const V& p) {
    int m=0;
    for(int h=0;h<k;h++) {
        if(p[h]==0) m|=1<<(2*h);
        if(p[h]==p[5]) m|=2<<(2*h);
    }
    return m;
}

void visit(P p,int d) {
    sort(p.begin(),p.end());
    assert(adjacent_find(p.begin(),p.end())==p.end());
    if(!seen.insert(p).second) {++hits;return;}
    ++nodes[d];
    int n=p.size();
    assert(n>=d+1 && n<=64);
    int64_t val[66][64];
    uint64_t hashv[66]={};
    int rep[66], ends[66]={}, ng=0;
    for(int i=0;i<66;i++) {
        for(int t=0;t<n;t++) {
            // Coefficients are nonnegative and sum to at most 27720.
            assert(p[t][5]>0 && p[t][5]<INT64_MAX/27720);
            int64_t x=int64_t(c[i][5])*p[t][5];
            for(int j=0;j<k;j++) x+=int64_t(c[i][j])*p[t][j];
            val[i][t]=x;
            hashv[i]=hashv[i]*11995408973635179863ULL+uint64_t(x);
        }
        int g=0;
        for(;g<ng;g++)
            if(hashv[i]==hashv[rep[g]] && equal(val[i],val[i]+n,val[rep[g]])) break;
        if(g==ng) rep[ng++]=i;
        ends[g]|=1<<lastpt[i];
    }

    int chosen=-1;
    vector<int> best;
    for(int g=0;g<ng;g++) {
        // At slope q, the deficit is the number of distinct right endpoints
        // j of chords of slope q: all points except the first on each line.
        if(!__builtin_parity(unsigned(ends[g]))) continue;
        if(!d) return;
        int i=rep[g];
        vector<int> options;
        for(int h=0;h<ng;h++) if(h!=g) {
            int j=rep[h];
            bool pos=false,neg=false;
            for(int t=0;t<n;t++) {
                pos|=val[i][t]>val[j][t];
                neg|=val[i][t]<val[j][t];
                if(pos && neg) break;
            }
            if(pos && neg) options.push_back(j);
            if(chosen>=0 && options.size()>=best.size()) break;
        }
        if(options.empty()) return;
        if(chosen<0 || options.size()<best.size()) {chosen=i;best.swap(options);}
    }
    if(chosen<0) {
        ++kept;
        cout<<"RETAIN "<<w<<" dimension "<<d<<" vertices";
        for(const auto& v:p) {
            cout<<" (";
            for(int j=0;j<k;j++) cout<<v[j]<<",";
            cout<<v[5]<<")";
        }
        cout<<endl;
        return;
    }

    // Every face of this affine slice of the cube is determined by tight
    // cube facets. Two vertices form an edge iff their common tight facets
    // contain no third vertex.
    int active[64];
    for(int t=0;t<n;t++) active[t]=tight(p[t]);
    vector<pair<int,int>> edges;
    for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) {
        int f=active[i]&active[j];
        bool edge=true;
        for(int t=0;t<n;t++) if(t!=i && t!=j && (active[t]&f)==f) {
            edge=false;break;
        }
        if(edge) edges.emplace_back(i,j);
    }
    for(int other:best) {
        int64_t s[64];
        P out;
        for(int t=0;t<n;t++) {
            s[t]=val[chosen][t]-val[other][t];
            if(!s[t]) out.push_back(p[t]);
        }
        for(auto [i,j]:edges) {
            if(!s[i] || !s[j] || (s[i]>0)==(s[j]>0)) continue;
            int64_t x=abs(s[j]),y=abs(s[i]),z=gcd(x,y);
            x/=z;y/=z;
            V v{};
            int64_t content=0;
            for(int h=0;h<6;h++) {
                __int128 hval=(__int128)x*p[i][h]+(__int128)y*p[j][h];
                assert(hval>=0 && hval<INT64_MAX);
                v[h]=int64_t(hval);
                content=gcd(content,v[h]);
            }
            for(auto& coord:v) coord/=content;
            out.push_back(v);
        }
        visit(move(out),d-1);
    }
}

void runword() {
    int id[11], idx=0;
    for(int i=0;i<11;i++) id[i]=w[i]=='2'?idx++:-1;
    assert(idx==k);
    int h=0;
    for(int i=0;i<11;i++) for(int j=i+1;j<=11;j++,h++) {
        lastpt[h]=j;
        fill(c[h],c[h]+6,0);
        int scale=27720/(j-i);
        for(int u=i;u<j;u++) {
            if(w[u]=='1') c[h][5]+=scale;
            if(w[u]=='2') c[h][id[u]]+=scale;
        }
    }
    P cube;
    for(int m=0;m<(1<<k);m++) {
        V v{};
        for(int j=0;j<k;j++) v[j]=(m>>j)&1;
        v[5]=1;
        cube.push_back(v);
    }
    seen.clear();
    visit(move(cube),k);
}

int main() {
    for(auto [z,o]:vector<pair<int,int>>{{4,6},{6,4},{8,2},{4,4},{6,2},{4,2}}) {
        k=11-z-o;
        w=string(z,'0')+string(o,'1')+string(k,'2');
        nodes.fill(0); hits=kept=0;
        int masks=0;
        auto start=chrono::steady_clock::now();
        do {
            if(w>string(w.rbegin(),w.rend())) continue;
            runword(); ++masks;
            if(k==5 && masks%500==0)
                cout<<"progress "<<masks<<"/3480 retained "<<kept<<endl;
        } while(next_permutation(w.begin(),w.end()));
        cout<<"z,o,k "<<z<<","<<o<<","<<k<<" masks "<<masks<<" nodes";
        for(int d=0;d<=k;d++) {cout<<" "<<nodes[d];grand[d]+=nodes[d];}
        cout<<" memo "<<hits<<" retained "<<kept<<" seconds "
            <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
        allhits+=hits; allkept+=kept;
    }
    cout<<"TOTAL nodes ascending dimension";
    for(auto n:grand) cout<<" "<<n;
    cout<<" sum "<<accumulate(grand.begin(),grand.end(),int64_t(0))
        <<" memo "<<allhits<<" retained "<<allkept<<endl;
}
'''
with tempfile.TemporaryDirectory(prefix="step12_exact_") as tmp:
    path = Path(tmp)
    (path/"run.cpp").write_text(src)
    subprocess.run(["g++", "-std=c++17", "-O3", str(path/"run.cpp"),
                    "-o", str(path/"run")], check=True)
    subprocess.run([str(path/"run")], check=True)
```
