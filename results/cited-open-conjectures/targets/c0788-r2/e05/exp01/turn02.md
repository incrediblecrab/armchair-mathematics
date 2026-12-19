```python
from pathlib import Path
import numpy as np
import struct
import subprocess
import shutil

work = Path("/tmp/harborth12_rvkurr5l")
files = sorted(work.glob("h*_*.npz"))
assert files, "The first-turn profile tables are missing"
with (work/"profiles.bin").open("wb") as out:
    for f in files:
        with np.load(f) as z:
            a,b,s = z["a"],z["b"],z["s"]
            assert s.shape == (len(a),len(b))
            out.write(struct.pack("<II",len(a),len(b)))
            out.write(a.tobytes())
            out.write(b.tobytes())
            out.write(s.astype("<i4",copy=False).tobytes())

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using U = uint64_t;
using Row = array<uint8_t,12>;
constexpr int ds[] = {1,2,3,4,6};
constexpr int mult[] = {12,3,4,3,1};

struct Shape {
    Row prefix{}, limit{};
    array<int,6> sum{};
    U sumkey=0;
    int best=0, lower=0;
    bool queried=false;
};
struct Table {
    unordered_map<U,int> id;
    vector<Shape> shapes;
    unordered_map<U,vector<int>> buckets;
};
Table tables[5];

U shape_key(const Row& c,int d) {
    int m=12/d;
    U blocks[6]{};
    for(int r=0;r<d;r++) {
        uint8_t x[12];
        int sum=0;
        for(int j=0;j<m;j++) { x[j]=c[r+d*j]; sum+=x[j]; }
        sort(x,x+m,greater<uint8_t>());
        U b=sum;
        for(int j=0;j<m;j++) b=(b<<4)|x[j];
        blocks[r]=b;
    }
    sort(blocks,blocks+d,greater<U>());
    U k=0, mask=(U(1)<<(4*m))-1;
    for(int r=0;r<d;r++) k=(k<<(4*m))|(blocks[r]&mask);
    return k;
}

Shape decode(U key,int d,int score) {
    Shape s;
    Row c{};
    for(int i=11;i>=0;i--) { c[i]=key&15; key>>=4; }
    int m=12/d;
    for(int r=0;r<d;r++) {
        int base=r*m, p=0;
        for(int k=1;k<=m;k++) {
            p+=c[base+k-1];
            s.prefix[base+k-1]=p;
            int lim=0;
            for(int j=0;j<m;j++) lim+=min<int>(c[base+j],d*k);
            s.limit[base+k-1]=lim;
        }
        s.sum[r]=p; s.sumkey=(s.sumkey<<5)|p;
    }
    s.best=score;
    return s;
}

bool match(const array<int,6>& edges,int d,int i,int used) {
    if(i==d) return true;
    int avail=edges[i]&~used;
    while(avail) {
        int bit=avail&-avail;
        if(match(edges,d,i+1,used|bit)) return true;
        avail-=bit;
    }
    return false;
}

bool compatible(const Shape& a,const Shape& b,int d) {
    int m=12/d;
    array<int,6> edges{};
    for(int i=0;i<d;i++) {
        for(int j=0;j<d;j++) if(a.sum[i]==b.sum[j]) {
            bool ok=true;
            // Each intersection of two rows contains at most d points.
            // Thus k partner rows can receive at most sum_h min(c_h,dk).
            for(int k=0;k<m-1;k++)
                if(b.prefix[j*m+k]>a.limit[i*m+k]) { ok=false;break; }
            if(ok) edges[i]|=1<<j;
        }
        if(!edges[i]) return false;
    }
    return match(edges,d,0,0);
}

struct Candidate { Row c; int score; array<int,5> id; };
int main() {
    ifstream in("profiles.bin",ios::binary);
    vector<Candidate> candidates;
    int seen=0;
    uint32_t na,nb;
    while(in.read(reinterpret_cast<char*>(&na),4)) {
        in.read(reinterpret_cast<char*>(&nb),4);
        vector<array<uint8_t,6>> a(na),b(nb);
        vector<int32_t> scores(size_t(na)*nb);
        in.read(reinterpret_cast<char*>(a.data()),6*na);
        in.read(reinterpret_cast<char*>(b.data()),6*nb);
        in.read(reinterpret_cast<char*>(scores.data()),4*scores.size());
        assert(in);
        for(unsigned i=0;i<na;i++) for(unsigned j=0;j<nb;j++) {
            seen++;
            Candidate v{};
            for(int h=0;h<6;h++) { v.c[2*h]=a[i][h];v.c[2*h+1]=b[j][h]; }
            v.score=scores[size_t(i)*nb+j];
            for(int t=0;t<5;t++) {
                auto& T=tables[t];
                auto key=shape_key(v.c,ds[t]);
                auto [it,added]=T.id.emplace(key,int(T.shapes.size()));
                int id=it->second;
                if(added) T.shapes.push_back(decode(key,ds[t],v.score));
                else T.shapes[id].best=min(T.shapes[id].best,v.score);
                v.id[t]=id;
            }
            if(v.score<=0) candidates.push_back(v);
        }
    }
    assert(seen==12299848 && candidates.size()==150207);
    for(int t=0;t<5;t++) {
        auto& T=tables[t];
        for(int i=0;i<int(T.shapes.size());i++)
            T.buckets[T.shapes[i].sumkey].push_back(i);
        for(auto& kv:T.buckets)
            sort(kv.second.begin(),kv.second.end(),[&](int a,int b){
                return T.shapes[a].best<T.shapes[b].best;
            });
        cout<<"d="<<ds[t]<<" block shapes="<<T.shapes.size()
            <<" block-total keys="<<T.buckets.size()<<endl;
    }

    // Designate a globally minimum-score direction. Its partners have
    // scores >= its own score as well as >= the compatibility lower bounds.
    ofstream out("partner_survivors.bin",ios::binary);
    int kept=0,keptzero=0,withoutMinimum=0;
    array<int,13> hist{};
    for(const auto& v:candidates) {
        int64_t lb=v.score, relaxed=v.score;
        for(int t=0;t<5;t++) {
            auto& T=tables[t];
            auto& q=T.shapes[v.id[t]];
            if(!q.queried) {
                bool found=false;
                for(int id:T.buckets.at(q.sumkey)) {
                    const auto& p=T.shapes[id];
                    if(compatible(q,p,ds[t])) { q.lower=p.best;found=true;break; }
                }
                assert(found);
                q.queried=true;
            }
            relaxed+=int64_t(mult[t])*q.lower;
            lb+=int64_t(mult[t])*max(v.score,q.lower);
        }
        withoutMinimum+=(relaxed<=0);
        if(lb<=0) {
            kept++; keptzero+=(v.score==0);
            hist[*max_element(v.c.begin(),v.c.end())]++;
            out.write(reinterpret_cast<const char*>(v.c.data()),12);
            out.write(reinterpret_cast<const char*>(&v.score),4);
        }
    }
    cout<<"Nonpositive: "<<candidates.size()
        <<"; compatible-score survivors without minimum designation: "<<withoutMinimum
        <<"; with minimum designation: "<<kept<<" (zero: "<<keptzero<<")\n";
    for(int i=0;i<=12;i++) if(hist[i])
        cout<<"maximum row "<<i<<": "<<hist[i]<<'\n';
}
'''
(work/"partners.cpp").write_text(src)
cc = shutil.which("g++") or shutil.which("clang++") or "c++"
subprocess.run([cc,"-std=c++17","-O3","partners.cpp","-o","partners"],cwd=work,check=True)
subprocess.run(["./partners"],cwd=work,check=True)
```
