```python
from pathlib import Path
import tempfile, subprocess

work = Path(tempfile.mkdtemp(prefix="step12_", dir="."))
print("workspace:", work, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;

// Intersect the scalar step parameter cube with interval-mean equalities.
// Vertices are primitive homogeneous integer coordinates (denominator last).
using V = array<long long,6>;
using Poly = vector<V>;
int k, a[66], b[66], coeff[66][6];
string word;
set<Poly> seen;
long long nodes[6], duplicateNodes, families, masks, totalMasks;
ofstream survivors;
int tight(const V& p) {
    int t=0;
    for(int h=0;h<k;h++) {
        if(p[h]==0) t|=1<<(2*h);
        if(p[h]==p[5]) t|=2<<(2*h);
    }
    return t;
}
void visit(Poly poly, int d) {
    sort(poly.begin(),poly.end());
    if(!seen.insert(poly).second) {++duplicateNodes;return;}
    ++nodes[d];
    int nv=poly.size();
    assert(nv<=64);
    long long val[66][64];
    uint64_t hashv[66]={};
    int rep[66], ends[66]={}, groups=0;
    // 27720 times the mean, evaluated at a vertex, times its denominator.
    for(int i=0;i<66;i++) {
        for(int t=0;t<nv;t++) {
            long long x=coeff[i][5]*poly[t][5];
            for(int j=0;j<k;j++) x+=coeff[i][j]*poly[t][j];
            val[i][t]=x;
            hashv[i]=hashv[i]*11995408973635179863ULL+uint64_t(x);
        }
        int g=0;
        for(;g<groups;g++)
            if(hashv[i]==hashv[rep[g]] &&
               equal(val[i],val[i]+nv,val[rep[g]])) break;
        if(g==groups) rep[groups++]=i;
        ends[g]|=1<<b[i];
    }
    // Each occupied line loses one point for each non-first endpoint.
    int chosen=-1;
    vector<int> best;
    for(int g=0;g<groups;g++) {
        if(!__builtin_parity(unsigned(ends[g]))) continue;
        if(!d) return;
        int i=rep[g];
        vector<int> candidates;
        for(int h=0;h<groups;h++) if(h!=g) {
            int j=rep[h];
            bool pos=false,neg=false;
            for(int t=0;t<nv;t++) {
                pos|=val[i][t]>val[j][t];
                neg|=val[i][t]<val[j][t];
                if(pos && neg) break;
            }
            // Only proper cuts reach the relative interior. Boundary-only
            // coincidences pin an unknown to 0 or 1, covered by another mask.
            if(pos && neg) candidates.push_back(j);
            if(chosen>=0 && candidates.size()>=best.size()) break;
        }
        if(candidates.empty()) return;
        if(chosen<0 || candidates.size()<best.size()) {
            chosen=i;best.swap(candidates);
        }
    }
    if(chosen<0) {
        ++families;
        survivors<<word<<" dim="<<d<<" hull";
        for(auto p:poly) {
            survivors<<" (";
            for(int j=0;j<k;j++) survivors<<p[j]<<",";
            survivors<<p[5]<<")";
        }
        survivors<<"\n";
        // Keep the entire affine space, not just its generic point.
        return;
    }
    int sat[64];
    for(int t=0;t<nv;t++) sat[t]=tight(poly[t]);
    vector<pair<int,int>> edges;
    for(int i=0;i<nv;i++) for(int j=i+1;j<nv;j++) {
        int f=sat[i]&sat[j];
        bool edge=true;
        for(int t=0;t<nv;t++) if(t!=i && t!=j && (sat[t]&f)==f) {
            edge=false;break;
        }
        if(edge) edges.emplace_back(i,j);
    }
    for(int other:best) {
        long long s[64];
        Poly q;
        for(int t=0;t<nv;t++) {
            s[t]=val[chosen][t]-val[other][t];
            if(!s[t]) q.push_back(poly[t]);
        }
        for(auto [i,j]:edges) {
            if(!s[i] || !s[j] || (s[i]>0)==(s[j]>0)) continue;
            long long x=llabs(s[j]),y=llabs(s[i]),z=gcd(x,y);
            x/=z;y/=z;
            V p{};
            long long content=0;
            for(int h=0;h<6;h++) {
                __int128 v=(__int128)x*poly[i][h]+(__int128)y*poly[j][h];
                assert(v>=0 && v<INT64_MAX);
                p[h]=(long long)v;
                content=gcd(content,p[h]);
            }
            for(auto& v:p) v/=content;
            q.push_back(p);
        }
        assert(int(q.size())>=d);
        visit(move(q),d-1);
    }
}
void runword() {
    int id[11], idx=0;
    for(int i=0;i<11;i++) id[i]=word[i]=='2'?idx++:-1;
    assert(idx==k);
    int h=0;
    for(int i=0;i<11;i++) for(int j=i+1;j<=11;j++,h++) {
        a[h]=i;b[h]=j;
        fill(coeff[h],coeff[h]+6,0);
        int scale=27720/(j-i);
        for(int u=i;u<j;u++) {
            if(word[u]=='1') coeff[h][5]+=scale;
            if(word[u]=='2') coeff[h][id[u]]+=scale;
        }
    }
    Poly root;
    for(int mask=0;mask<(1<<k);mask++) {
        V p{};
        for(int j=0;j<k;j++) p[j]=(mask>>j)&1;
        p[5]=1;root.push_back(p);
    }
    seen.clear();
    visit(move(root),k);
}
int main(int argc,char** argv) {
    int z=atoi(argv[1]),o=atoi(argv[2]),skip=atoi(argv[3]),limit=atoi(argv[4]);
    k=11-z-o;
    survivors.open(argv[5],ios::app);
    assert(survivors && k>=0 && k<=5);
    word=string(z,'0')+string(o,'1')+string(k,'2');
    auto start=chrono::steady_clock::now();
    do {
        if(word>string(word.rbegin(),word.rend())) continue;
        if(totalMasks++<skip) continue;
        if(masks>=limit) break;
        runword();++masks;
    } while(next_permutation(word.begin(),word.end()));
    cout<<"z,o="<<z<<","<<o<<" skip="<<skip<<" finished="<<masks
        <<" nodes[d=0..k]=";
    for(int d=0;d<=k;d++) cout<<(d?",":"")<<nodes[d];
    cout<<" memo_hits="<<duplicateNodes<<" retained="<<families
        <<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
'''
(work/"search.cpp").write_text(src)
subprocess.run(["g++","-O3","-std=c++17",str(work/"search.cpp"),"-o",str(work/"search")],check=True)
out=work/"retained.txt"
for z,o,lim in [(4,6,99999),(6,4,99999),(8,2,99999),
                (4,4,99999),(6,2,99999),(4,2,100)]:
    subprocess.run([str((work/"search").resolve()),str(z),str(o),"0",str(lim),str(out)],check=True)
print("first retained families:",out.read_text().splitlines()[:8])
```
