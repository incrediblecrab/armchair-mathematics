```python
from pathlib import Path
import shutil
import subprocess
import tempfile

work = Path(tempfile.mkdtemp(prefix="w15-census-", dir=".")).resolve()
print("Census directory:", work, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;

using I = long long;
int D, n, addv[81][81], negv[81], dig[81][4], dotv[81][81];
vector<int> normals;
ofstream retained("retained.tsv");

struct Cap {
    vector<int> p, label, frame, coord;
    array<int,81> idx, color, chart;
    string key;

    explicit Cap(vector<int> a): p(a) {
        sort(p.begin(),p.end());
        int h=p.size();
        idx.fill(-1); color.fill(-1);
        vector<string> sig(h);
        for(int v:normals) {
            int c[3]={};
            for(int x:p) ++c[dotv[v][x]];
            for(int i=0;i<h;++i) {
                int t=dotv[v][p[i]];
                sig[i].push_back(char(8*c[t]+min(c[(t+1)%3],c[(t+2)%3])));
            }
        }
        for(auto &s:sig) sort(s.begin(),s.end());
        vector<int> ord(h);
        iota(ord.begin(),ord.end(),0);
        sort(ord.begin(),ord.end(),[&](int i,int j){return sig[i]<sig[j];});
        label.resize(h);
        int k=0;
        for(int j=0;j<h;++j) {
            int i=ord[j];
            if(j && sig[i]!=sig[ord[j-1]]) ++k;
            key+=sig[i];
            label[i]=color[p[i]]=k;
            idx[p[i]]=i;
        }
    }

    void make_chart() {
        int h=p.size(), freq[12]={};
        for(int t:label) ++freq[t];
        vector<int> ord(h);
        iota(ord.begin(),ord.end(),0);
        stable_sort(ord.begin(),ord.end(),[&](int i,int j){
            return freq[label[i]]<freq[label[j]];
        });
        int o=p[ord[0]], m=1;
        frame={ord[0]};
        chart[0]=o;
        while(m<n) {
            int i=-1;
            for(int j:ord)
                if(find(chart.begin(),chart.begin()+m,p[j])==chart.begin()+m) {
                    i=j; break;
                }
            assert(i>=0);
            frame.push_back(i);
            int v=addv[p[i]][negv[o]];
            for(int t=0;t<m;++t) {
                chart[t+m]=addv[chart[t]][v];
                chart[t+2*m]=addv[chart[t+m]][v];
            }
            m*=3;
        }
        coord.resize(h);
        for(int t=0;t<n;++t) if(idx[chart[t]]>=0) coord[idx[chart[t]]]=t;
    }
};

// For equivalence, stop at the first map; for a stabilizer, record every map.
struct Maps {
    const Cap &a,&b;
    vector<vector<int>> *out;
    array<int,81> im;

    bool visit(int level,int m) {
        if(m==n) {
            if(!out) return true;
            vector<int> perm;
            for(int t:a.coord) perm.push_back(b.idx[im[t]]);
            out->push_back(perm);
            return false;
        }
        int col=a.label[a.frame[level]];
        for(int x:b.p) {
            if(b.color[x]!=col || find(im.begin(),im.begin()+m,x)!=im.begin()+m)
                continue;
            int v=addv[x][negv[im[0]]];
            bool ok=true;
            for(int t=0;t<m && ok;++t) {
                int y=im[t+m]=addv[im[t]][v];
                int z=im[t+2*m]=addv[y][v];
                ok=b.color[y]==a.color[a.chart[t+m]] &&
                   b.color[z]==a.color[a.chart[t+2*m]];
            }
            if(ok && visit(level+1,3*m)) return true;
        }
        return false;
    }

    bool run() {
        for(int x:b.p) if(b.color[x]==a.label[a.frame[0]]) {
            im[0]=x;
            if(visit(1,1)) return true;
        }
        return false;
    }
};

struct Stats {
    I caps=0, raw=0, orb=0, missRaw=0, missOrb=0, unresolvedRaw=0, unresolvedOrb=0;
    I deficitRaw=0, noSixRaw=0;
    int min12=1000000, minSix=1000000, minMixed=1000000000;
    map<int,pair<I,I>> cover;
} st[13];

void test(const Cap &a) {
    int h=a.p.size(), d=15-h;
    Stats &s=st[h];
    ++s.caps;
    vector<vector<int>> aut;
    Maps{a,a,&aut,{}}.run();
    assert(!aut.empty());
    vector<bool> seen(1<<h);
    vector<int> six;
    for(int mask=0;mask<(1<<h);++mask) {
        if(seen[mask] || __builtin_popcount((unsigned)mask)!=d) continue;
        int mult=0;
        for(auto &perm:aut) {
            int b=0;
            for(int i=0;i<h;++i) if((mask>>i)&1) b|=1<<perm[i];
            if(!seen[b]) {seen[b]=true; ++mult;}
        }
        assert(mult>0);
        ++s.orb; s.raw+=mult;
        vector<int> t=a.p;
        for(int i=0;i<h;++i) if((mask>>i)&1) t.push_back(a.p[i]);
        assert(t.size()==15);
        int total=0;
        for(int x:t) total=addv[total][x];
        int ways=0;
        for(int i=0;i<15;++i) for(int j=0;j<i;++j) {
            int need=addv[total][negv[addv[t[i]][t[j]]]];
            for(int k=0;k<j;++k) ways+=(t[k]==need);
        }
        if(ways) {s.min12=min(s.min12,ways); continue;}
        ++s.missOrb; s.missRaw+=mult;

        // Count indexed omitted five-token subsets, recording the kept sum.
        array<int,81> ten{};
        for(int i=4;i<15;++i) for(int j=3;j<i;++j) {
            int v=addv[t[i]][t[j]];
            for(int k=2;k<j;++k) {
                int w=addv[v][t[k]];
                for(int l=1;l<k;++l) {
                    int z=addv[w][t[l]];
                    for(int e=0;e<l;++e)
                        ++ten[addv[total][negv[addv[z][t[e]]]]];
                }
            }
        }
        assert(accumulate(ten.begin(),ten.end(),0)==3003);
        int cov=count_if(ten.begin(),ten.end(),[](int c){return c>0;});
        ++s.cover[cov].first; s.cover[cov].second+=mult;

        // Reserve two indices per carrier, except one at each possible defect.
        if(six.empty()) for(int bad=0;bad<h;++bad) {
            int dp[7][81]={}; dp[0][0]=1;
            for(int i=0;i<h;++i) for(int rep=0;rep<2-(i==bad);++rep)
                for(int k=6;k>0;--k) for(int x=0;x<n;++x)
                    dp[k][addv[x][a.p[i]]]+=dp[k-1][x];
            six.push_back(dp[6][0]);
        }
        s.deficitRaw+=I(mult)*h;
        s.noSixRaw+=I(mult)*count(six.begin(),six.end(),0);
        int m6=*min_element(six.begin(),six.end());
        s.minSix=min(s.minSix,m6);
        if(cov==81 && m6>0) {
            s.minMixed=min(s.minMixed,m6*(*min_element(ten.begin(),ten.end())));
        } else {
            ++s.unresolvedOrb; s.unresolvedRaw+=mult;
            retained<<D<<'\t'<<h<<'\t'<<mask<<'\t'<<mult<<'\t';
            for(int x:a.p) retained<<x<<',';
            retained<<'\t';
            for(int x=0;x<81;++x) if(!ten[x]) retained<<x<<',';
            retained<<'\t';
            for(int c:six) retained<<c<<',';
            retained<<'\n';
        }
    }
}

int main() {
    for(int x=0;x<81;++x) {
        int v=x;
        for(int j=0;j<4;++j) {dig[x][j]=v%3; v/=3;}
    }
    for(int x=0;x<81;++x) for(int y=0;y<81;++y) {
        int z=0,dot=0;
        for(int j=3;j>=0;--j) {
            z=z*3+(dig[x][j]+dig[y][j])%3;
            dot+=dig[x][j]*dig[y][j];
        }
        addv[x][y]=z; dotv[x][y]=dot%3;
        if(!z) negv[x]=y;
    }
    retained<<"dim\th\tdoubled_mask\torbit_size\tpoints\tten_holes\tsix_by_defect\n";
    for(D=1;D<=4;++D) {
        vector<int> f={0}; n=1;
        for(int j=0;j<D;++j) {f.push_back(n); n*=3;}
        normals.clear();
        for(int x=1;x<n;++x) if(x<negv[x]) normals.push_back(x);
        vector<Cap> layer; layer.emplace_back(f); layer.back().make_chart();
        for(int h=f.size();h<=12 && !layer.empty();++h) {
            cout<<"dimension "<<D<<" size "<<h<<" cap_orbits "<<layer.size()<<endl;
            if(h>=8) for(auto &a:layer) test(a);
            if(h==12) break;
            vector<Cap> next;
            unordered_map<string,vector<int>> bins;
            for(auto &a:layer) {
                bool blocked[81]={};
                for(int i=0;i<h;++i) {
                    blocked[a.p[i]]=true;
                    for(int j=0;j<i;++j)
                        blocked[negv[addv[a.p[i]][a.p[j]]]]=true;
                }
                for(int x=0;x<n;++x) if(!blocked[x]) {
                    auto p=a.p; p.push_back(x);
                    Cap b(p);
                    auto &ids=bins[b.key];
                    bool known=false;
                    for(int id:ids) if(Maps{next[id],b,nullptr,{}}.run()) {
                        known=true; break;
                    }
                    if(!known) {
                        b.make_chart(); ids.push_back(next.size());
                        next.push_back(move(b));
                    }
                }
            }
            layer=move(next);
        }
    }
    for(int h=8;h<=12;++h) {
        auto &s=st[h];
        cout<<"h="<<h<<" caps="<<s.caps<<" weighted_orbits="<<s.orb
            <<" labelled="<<s.raw<<" misses(orbits,labelled)="<<s.missOrb<<","<<s.missRaw
            <<" carrier_defects_labelled="<<s.deficitRaw<<" no_six_labelled="<<s.noSixRaw
            <<" unresolved(orbits,labelled)="<<s.unresolvedOrb<<","<<s.unresolvedRaw
            <<" min_direct="<<s.min12<<" min_six="<<s.minSix
            <<" min_certified_mixed="<<s.minMixed<<"\n";
        cout<<"ten_coverage:size(orbits,labelled)";
        for(auto [k,v]:s.cover) cout<<" "<<k<<"("<<v.first<<","<<v.second<<")";
        cout<<endl;
    }
}
'''
(work / "census.cpp").write_text(src)
cxx = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
if cxx is None:
    print("C++ compiler unavailable; use a pure-Python census next.")
else:
    subprocess.run([cxx, "-O3", "-std=c++17", "census.cpp", "-o", "census"], cwd=work, check=True)
    subprocess.run([str(work / "census")], cwd=work, check=True)
    with (work / "retained.tsv").open() as f:
        print("Retained cases (first 8 rows):")
        for _, line in zip(range(9), f):
            print(line.rstrip())
```
