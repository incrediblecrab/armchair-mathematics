```python
from pathlib import Path
from tempfile import mkdtemp
from hashlib import sha256
import shutil
import subprocess
import struct

work = Path(mkdtemp(prefix="s16-expand-"))
src = work / "expand.cpp"
src.write_text(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <deque>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using U = uint64_t;
const U I = 0xfedcba9876543210ULL;
int img(U x, int i) { return (x >> (4*i)) & 15; }
U sw(U x, int i, int j) {
    U d = img(x,i) ^ img(x,j);
    return x ^ (d << (4*i)) ^ (d << (4*j));
}
U prod(U a,U b) {
    U x=0;
    for(int i=0;i<16;++i) x |= U(img(b,img(a,i))) << (4*i);
    return x;
}
U mix64(U x) {
    x ^= x>>30; x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x>>27; x *= 0x94d049bb133111ebULL;
    return x^(x>>31);
}
struct Hash { size_t operator()(U x) const {return mix64(x);} };
vector<pair<int,int>> ts;
double now() {
    return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();
}

// Every occupied slot represents an actual odd permutation; the hash is
// used only for indexing, never as a substitute for equality.
struct Owners {
    vector<U> key;
    vector<int> val;
    size_t mask,used=0;
    Owners(size_t n) {
        size_t k=1024;
        while(k*0.68<n) k*=2;
        key.resize(k); val.resize(k); mask=k-1;
    }
    size_t findslot(U x) const {
        size_t k=mix64(x)&mask;
        while(val[k] && key[k]!=x) k=(k+1)&mask;
        return k;
    }
    int get(U x) const {return val[findslot(x)];}
    void put(U x,int v) {
        if((used+1)*10>7*(mask+1)) {
            Owners larger(2*used);
            for(size_t j=0;j<=mask;++j) if(val[j]) larger.put(key[j],val[j]);
            swap(*this,larger);
        }
        size_t k=findslot(x); assert(!val[k]);
        key[k]=x; val[k]=v; ++used;
    }
    void del(U x,int v) {
        size_t h=findslot(x); assert(val[h]==v);
        for(size_t j=(h+1)&mask;val[j];j=(j+1)&mask) {
            size_t home=mix64(key[j])&mask;
            if(((j-home)&mask)>=((j-h)&mask)) {
                key[h]=key[j]; val[h]=val[j]; h=j;
            }
        }
        val[h]=0; --used;
    }
};
struct Patch {
    int m;
    U p;
    vector<U> row,base,c={0};
    vector<int> nhit={-1},spare;
    unordered_map<U,int,Hash> idx;
    Owners occ;
    long covered=0;
    mt19937_64 &rng;
    Patch(int m,U p,const vector<U>& init,mt19937_64& rng):
        m(m),p(p),occ(max<size_t>(120*init.size(),8192)),rng(rng) {
        vector<U> sphere;
        for(int b=1;b<m;++b) for(int d=b+1;d<m;++d) for(int f=d+1;f<m;++f)
        for(int a=0;a<b;++a) for(int h=0;h<d;++h) for(int e=0;e<f;++e)
            sphere.push_back(sw(sw(sw(I,a,b),h,d),e,f));
        idx.reserve(2*sphere.size());
        for(U pin:{I,p}) for(U q:sphere) {
            U g=prod(q,pin);
            if(idx.emplace(g,(int)row.size()).second) {row.push_back(g);base.push_back(q);}
        }
        assert(init.size()>=2 && init[0]==I && init[1]==p);
        for(U x:init) insert(x);
        cout<<"m "<<m<<" shell "<<sphere.size()<<" union "<<row.size()
            <<" initially-covered "<<covered<<flush;
    }
    void insert(U x) {
        int id;
        if(spare.empty()) {id=c.size();c.push_back(x);nhit.push_back(0);}
        else {id=spare.back();spare.pop_back();c[id]=x;nhit[id]=0;}
        for(auto [i,j]:ts) {
            U y=sw(x,i,j);
            occ.put(y,id);
            nhit[id]+=idx.count(y);
        }
        covered+=nhit[id];
    }
    void erase(int id,vector<int>& displaced) {
        assert(id>2 && nhit[id]>=0);
        covered-=nhit[id];
        for(auto [i,j]:ts) {
            U y=sw(c[id],i,j);
            occ.del(y,id);
            auto it=idx.find(y);
            if(it!=idx.end()) displaced.push_back(it->second);
        }
        nhit[id]=-1;spare.push_back(id);
    }
    bool freecenter(U x) const {
        for(auto [i,j]:ts) if(occ.get(sw(x,i,j))) return false;
        return true;
    }
    vector<pair<int,U>> options(int r) {
        int cl[16],sz[16]={};
        fill(cl,cl+16,-1);
        for(int i=0;i<16;++i) if(cl[i]<0) {
            int j=i;
            do {cl[j]=i;++sz[i];j=img(base[r],j);} while(j!=i);
        }
        vector<pair<int,U>> opt;
        for(auto [i,j]:ts) if(cl[i]!=cl[j]) {
            int gain=(j<m) ? 2+sz[cl[i]]*sz[cl[j]] : 0;
            opt.emplace_back(gain*65536+int(rng()&65535),sw(row[r],i,j));
        }
        sort(opt.rbegin(),opt.rend());
        return opt;
    }
    bool solve(double deadline) {
        vector<int> order(row.size());
        iota(order.begin(),order.end(),0);
        shuffle(order.begin(),order.end(),rng);
        deque<int> pending;
        for(int r:order) if(!occ.get(row[r])) {
            bool placed=false;
            for(auto [score,x]:options(r)) if(freecenter(x)) {
                insert(x);placed=true;break;
            }
            if(!placed) pending.push_back(r);
        }
        cout<<" greedy-missing "<<row.size()-covered<<flush;
        long steps=0,best=covered;
        while(!pending.empty() && now()<deadline && covered<(long)row.size()) {
            int r=pending.front();pending.pop_front();
            if(occ.get(row[r])) continue;
            int bestcost=1000000000;
            U choice=0;
            vector<int> victims;
            for(auto [score,x]:options(r)) {
                int ids[120],nv=0,gain=0,loss=0;
                bool locked=false;
                for(auto [i,j]:ts) {
                    U y=sw(x,i,j);
                    int id=occ.get(y);
                    if(id==1 || id==2) {locked=true;break;}
                    gain+=idx.count(y);
                    if(id && find(ids,ids+nv,id)==ids+nv) {
                        ids[nv++]=id;loss+=nhit[id];
                    }
                }
                if(locked) continue;
                int cost=(loss-gain)*512+nv*16+int(rng()&15);
                if(cost<bestcost) {
                    bestcost=cost;choice=x;victims.assign(ids,ids+nv);
                }
                if(!nv) break;
            }
            assert(choice);
            vector<int> displaced;
            for(int id:victims) erase(id,displaced);
            insert(choice);
            for(int a:displaced) if(!occ.get(row[a])) pending.push_back(a);
            ++steps;best=max(best,covered);
        }
        cout<<" ejections "<<steps<<" best-missing "<<row.size()-best;
        return covered==(long)row.size();
    }
    vector<U> certify(const string& path) {
        vector<U> selected,neigh;
        neigh.reserve(occ.used);
        for(int k=1;k<(int)c.size();++k) if(nhit[k]>=0) {
            U x=c[k];
            selected.push_back(x);
            int parity=0,mask=0;
            for(int i=0;i<16;++i) {
                mask|=1<<img(x,i);
                for(int j=0;j<i;++j) parity^=img(x,j)>img(x,i);
            }
            assert(mask==65535 && !parity);
            for(auto [i,j]:ts) {
                U clear=~((15ULL<<(4*i))|(15ULL<<(4*j)));
                neigh.push_back((x&clear)|(U(img(x,i))<<(4*j))|(U(img(x,j))<<(4*i)));
            }
        }
        assert(selected[0]==I && selected[1]==p);
        sort(neigh.begin(),neigh.end());
        assert(adjacent_find(neigh.begin(),neigh.end())==neigh.end());
        long hits=0;
        for(U y:row) hits+=binary_search(neigh.begin(),neigh.end(),y);
        assert(hits==covered && neigh.size()==120*selected.size());
        ofstream os(path,ios::binary);
        os.write(reinterpret_cast<const char*>(selected.data()),selected.size()*sizeof(U));
        assert(os.good());
        cout<<" certified-hits "<<hits<<" centers "<<selected.size()
            <<" distinct-neighbors "<<neigh.size()<<endl;
        return selected;
    }
};
int main(int argc,char**argv) {
    assert(argc==8);
    string label=argv[1],out=argv[2];
    int lo=stoi(argv[3]),hi=stoi(argv[4]);
    double deadline=now()+stod(argv[5]);
    mt19937_64 rng(stoull(argv[6]));
    for(int i=0;i<16;++i) for(int j=i+1;j<16;++j) ts.emplace_back(i,j);
    U p=I;
    vector<vector<int>> cycles=(label=="5") ? vector<vector<int>>{{0,1,2,3,4}} :
        vector<vector<int>>{{0,1,2,3},{4,5}};
    for(auto cy:cycles) for(size_t k=0;k<cy.size();++k)
        p=(p&~(15ULL<<(4*cy[k])))|(U(cy[(k+1)%cy.size()])<<(4*cy[k]));
    vector<U> init={I,p};
    ifstream is(argv[7],ios::binary);
    U x;
    while(is.read(reinterpret_cast<char*>(&x),sizeof(U))) if(x!=I && x!=p) init.push_back(x);
    for(int m=lo;m<=hi && now()<deadline;++m) {
        Patch patch(m,p,init,rng);
        bool ok=patch.solve(deadline);
        init=patch.certify(out+"/"+label+"-"+to_string(m)+(ok?"-full":"-partial")+".u64");
        if(!ok) break;
    }
}
''')
exe = work / "expand"
cc = shutil.which("g++") or shutil.which("clang++") or "c++"
subprocess.run([cc, "-O3", "-std=c++17", str(src), "-o", str(exe)], check=True)
print("expansion executable and patches:", work, flush=True)
for label, expected in [
    ("5", "8a3eec4490ebf10f83df38b3a4ff69bf893fc870d7b09e25855e92acb1af494b"),
    ("42", "98c574b7c04701c1b781b509340943552bd6e7b2d30494aa506ce2f41b8846e8"),
]:
    old = Path("/tmp/s16-local-00ve0eja") / (label + ".inv16")
    seed = work / (label + "-seed.u64")
    if old.is_file():
        blob = old.read_bytes()
        assert sha256(blob).hexdigest() == expected
        with seed.open("wb") as f:
            for k in range(0, len(blob), 16):
                q = blob[k:k+16]
                f.write(struct.pack("=Q", sum(i << (4*j) for i,j in enumerate(q))))
        print(label, "continuing verified turn-1 seed", flush=True)
    else:
        seed.touch()
        print(label, "fresh search from both mandatory pins", flush=True)
    subprocess.run([str(exe), label, str(work), "10", "16", "124",
                    str(16000+int(label)), str(seed)], check=True)
    for artifact in sorted(work.glob(label + "-[0-9][0-9]-*.u64")):
        print(artifact.name, sha256(artifact.read_bytes()).hexdigest(), flush=True)
```
