```python
from collections import Counter
from functools import cache
from math import comb, prod
from pathlib import Path
import shutil
import subprocess
import tempfile
import sympy as sp

q = sp.symbols("q")
t = [None] + [1/(1-q**j) for j in range(1, 5)]
D4 = prod(1-q**j for j in range(1, 5))
# Edge inclusion-exclusion, respectively for K1 + P3, P4, and K1,3.
four = [
    t[1]**4 - 2*t[1]**2*t[2] + t[1]*t[3],
    t[1]**4 - 3*t[1]**2*t[2] + 2*t[1]*t[3] + t[2]**2 - t[4],
    t[1]**4 - 3*t[1]**2*t[2] + 3*t[1]*t[3] - t[4],
]
nums = [sp.Poly(sp.cancel(D4*f), q, domain=sp.ZZ) for f in four]
M = sp.Matrix([[f.nth(i) for i in range(7)] for f in nums])
assert max(f.degree() for f in nums) <= 6 < sp.totient(26) and M.rank() == 3
print("D4 numerators in ascending degree; rank:", M.tolist(), M.rank(), flush=True)

r = [0]
def forest_count(n, cap):
    v = [1] + [0]*n
    for d in range(1, cap+1):
        w = v.copy()
        for j in range(1, n//d+1):
            m = comb(r[d]+j-1, j)
            for i in range(n-j*d+1):
                w[i+j*d] += v[i]*m
        v = w
    return v[n]

for n in range(1, 16):
    r.append(forest_count(n-1, n-1))
balanced, unique = comb(r[15]+1, 2), forest_count(29, 14)
assert (balanced, unique) == (3855429766, 10975442036)
print("Rooted halves:", r[15], "class cardinalities (not residue checks):",
      balanced, unique, flush=True)

work = Path(tempfile.mkdtemp(prefix="ps30-", dir=".")).resolve()
print("Reusable run directory:", work.name, flush=True)

def profiles(rem, lo=1):
    if not rem:
        yield ()
    for d in range(lo, min(14, rem)+1):
        for rest in profiles(rem-d, d):
            yield (d,) + rest

@cache
def ways(xs):
    return prod(comb(r[d]+k-1, k) for d,k in Counter(xs).items())

parts = list(profiles(29))
assert sum(map(ways, parts)) == unique
sides = set()
with (work/"splits.txt").open("x") as out:
    for xs in parts:
        def cost(i):
            a, b = ways(xs[:i]), ways(xs[i:])
            return max(a,b), a*b, abs(29-2*sum(xs[:i]))
        i = min(range(1, len(xs)), key=cost)
        sides.update((xs[:i], xs[i:]))
        print(len(xs), i, *xs, file=out)
print("Unique-centroid profiles:", len(parts), "distinct bundle profiles:", len(sides),
      "bundle records:", sum(map(ways, sides)), "largest bundle list:", max(map(ways,sides)),
      flush=True)

core = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using U=uint64_t;
using W=__uint128_t;
using Key=uint32_t;
constexpr U p=(U(1)<<61)-1;
U invd[31];
inline U red(W z){
    U a=U(z), b=U(z>>64);
    U x=(a&p)+(a>>61)+((b<<3)&p)+(b>>58);
    x=(x&p)+(x>>61);
    return x>=p?x-p:x;
}
inline U subm(U x,U y){return x>=y?x-y:x+p-y;}
U mpow(U a,U e){
    U v=1;
    while(e){if(e&1)v=red(W(v)*a);a=red(W(a)*a);e>>=1;}
    return v;
}
struct Root{
    vector<int> ch;
    array<U,16> P{};
    U f=0;
    Key key=0;
    int n=0;
};
vector<Root> R;
int endn[16]={};
void build(int n,int rem,int last,vector<int>& ch){
    if(rem){
        for(int id=min(last,endn[rem]-1);id>=0;--id){
            ch.push_back(id);
            build(n,rem-R[id].n,id,ch);
            ch.pop_back();
        }
        return;
    }
    Root x;
    x.n=n; x.ch=ch; x.P[1]=1;
    int d=1;
    for(int id:ch){
        const Root& b=R[id];
        array<W,16> acc{};
        for(int i=1;i<=d;++i){
            acc[i]+=W(x.P[i])*b.f;
            for(int j=1;j<=b.n;++j)acc[i+j]+=W(x.P[i])*(p-b.P[j]);
        }
        d+=b.n;
        for(int i=1;i<=d;++i)x.P[i]=red(acc[i]);
        x.key+=b.key;
    }
    assert(d==n);
    W z=0;
    for(int j=1;j<=n;++j)z+=W(x.P[j])*invd[j];
    x.f=red(z);
    // Base-32 digits, high to low: leaves, pendant pairs, triples,
    // middle-rooted triples, four-vertex paths, four-vertex stars.
    if(n==1)x.key+=1u<<25;
    if(n==2)x.key+=1u<<20;
    if(n==3)x.key+=(1u<<15)+(ch.size()==2?(1u<<10):0u);
    if(n==4){
        bool star=ch.size()==3 || (ch.size()==1 && R[ch[0]].ch.size()==2);
        x.key+=star?1u:(1u<<5);
    }
    R.push_back(move(x));
}
void initroots(){
    for(int j=1;j<=30;++j){
        U d=p+1-(U(1)<<j);
        invd[j]=mpow(d,p-2);
        assert(red(W(d)*invd[j])==1);
    }
    vector<int> ch;
    R.reserve(150000);
    for(int n=1;n<=15;++n){
        build(n,n-1,endn[n-1]-1,ch);
        endn[n]=int(R.size());
    }
    assert(endn[15]-endn[14]==87811);
}
void emit_tree(int id,int parent,int& next,vector<pair<int,int>>& edges){
    int u=next++;
    if(parent>=0)edges.emplace_back(parent,u);
    for(int c:R[id].ch)emit_tree(c,u,next,edges);
}
'''
(work/"core.hpp").write_text(core, encoding="ascii")

src = r'''
#include "core.hpp"
using Vec=array<U,15>;
Vec dual(const Root& x){
    Vec ret{};
    for(int j=1;j<=15;++j){
        W z=0;
        for(int i=1;i<=15;++i)z+=W(x.P[i])*invd[i+j];
        ret[j-1]=subm(red(W(x.f)*invd[j]),red(z));
    }
    return ret;
}
inline U dot(const Vec& a,const Vec& b){
    W z=0;
    for(int j=0;j<15;++j)z+=W(a[j])*b[j];
    return red(z);
}
struct Group{ Key k; vector<Vec> rows,cols; vector<int> ids; };
struct Batch{ vector<pair<int,int>> jobs; U size=0; };
int main(int argc,char** argv){
    using Clock=chrono::steady_clock;
    auto t0=Clock::now();
    auto elapsed=[&](){return chrono::duration<double>(Clock::now()-t0).count();};
    int start=argc>1?stoi(argv[1]):0;
    double seconds=argc>2?stod(argv[2]):215;
    initroots();
    map<Key,vector<int>> bykey;
    for(int id=endn[14];id<endn[15];++id)bykey[R[id].key].push_back(id);
    vector<Group> g;
    for(auto& kv:bykey){
        g.emplace_back();
        auto& a=g.back();
        a.k=kv.first; a.ids=move(kv.second);
        a.rows.reserve(a.ids.size()); a.cols.reserve(a.ids.size());
        for(int id:a.ids){
            a.rows.push_back(dual(R[id]));
            a.cols.emplace_back();
            copy_n(R[id].P.begin()+1,15,a.cols.back().begin());
        }
    }
    // Independent composition sum for the join of two end-rooted paths.
    U path[31]={1};
    for(int n=1;n<=30;++n)for(int k=1;k<=n;++k){
        U v=red(W(path[n-k])*invd[k]);
        path[n]=red(W(path[n])+((k&1)?v:p-v));
    }
    int idpath=0;
    for(int n=2;n<=15;++n){
        int found=-1;
        for(int id=endn[n-1];id<endn[n];++id)
            if(R[id].ch.size()==1 && R[id].ch[0]==idpath){found=id;break;}
        assert(found>=0);idpath=found;
    }
    Vec pathcol;
    copy_n(R[idpath].P.begin()+1,15,pathcol.begin());
    assert(path[15]==R[idpath].f && path[30]==dot(dual(R[idpath]),pathcol));
    map<Key,Batch> batches;
    for(int a=0;a<int(g.size());++a)for(int b=a;b<int(g.size());++b){
        auto& batch=batches[g[a].k+g[b].k];
        U x=g[a].ids.size(), y=g[b].ids.size();
        batch.size+=a==b?x*(x+1)/2:x*y;
        batch.jobs.emplace_back(a,b);
    }
    U total=0,big=0;
    for(const auto& kv:batches){total+=kv.second.size;big=max(big,kv.second.size);}
    assert(total==3855429766ULL && start>=0 && start<=int(batches.size()));
    cout<<"balanced full batches="<<batches.size()<<" largest="<<big
        <<" half keys="<<g.size()<<" F_path30(2) mod p="<<path[30]<<endl;

    auto scan=[&](const Batch& batch,auto consume){
        for(auto ab:batch.jobs){
            const auto& a=g[ab.first]; const auto& b=g[ab.second];
            for(size_t i=0;i<a.ids.size();++i)
                for(size_t j=ab.first==ab.second?i:0;j<b.ids.size();++j)
                    consume(dot(a.rows[i],b.cols[j]),a,i,b,j);
        }
    };
    int index=0,done=0;
    U checked=0,prefix=0,xorsum=0;
    for(const auto& kv:batches){
        if(index<start){prefix+=kv.second.size;++index;continue;}
        if(done && elapsed()>=seconds)break;
        const Batch& batch=kv.second;
        int bits=0;
        while(batch.size>(U(8000000)<<bits))++bits;
        U seen=0;
        vector<U> ties;
        for(unsigned part=0;part<(1u<<bits);++part){
            vector<U> vals;
            vals.reserve((batch.size>>bits)+64);
            scan(batch,[&](U v,const Group&,size_t,const Group&,size_t){
                if((v>>(61-bits))==part){vals.push_back(v);xorsum^=v;}
            });
            seen+=vals.size();
            sort(vals.begin(),vals.end());
            for(size_t i=1;i<vals.size();++i)
                if(vals[i]==vals[i-1] && (ties.empty() || ties.back()!=vals[i]))
                    ties.push_back(vals[i]);
        }
        assert(seen==batch.size);
        if(!ties.empty()){
            sort(ties.begin(),ties.end());
            cout<<"TIED BATCH index="<<index<<" key="<<kv.first
                <<" repeated residues="<<ties.size()<<endl;
            scan(batch,[&](U v,const Group& a,size_t i,const Group& b,size_t j){
                if(!binary_search(ties.begin(),ties.end(),v))return;
                vector<pair<int,int>> edges;int next=0;
                emit_tree(a.ids[i],-1,next,edges); emit_tree(b.ids[j],0,next,edges);
                assert(next==30 && edges.size()==29);
                cout<<"candidate residue="<<v<<" edges=[";
                for(size_t k=0;k<edges.size();++k)
                    cout<<(k?",":"")<<"("<<edges[k].first<<","<<edges[k].second<<")";
                cout<<"]\n";
            });
            cout<<"collision-free indices=["<<start<<","<<index<<") count="<<checked<<endl;
            return 0;
        }
        checked+=seen;++index;++done;
    }
    cout<<"BALANCED collision-free indices=["<<start<<","<<index<<")"
        <<" count="<<checked<<" prefix before start="<<prefix
        <<" xor="<<xorsum<<" next="<<index<<"/"<<batches.size()
        <<" elapsed="<<elapsed()<<endl;
}
'''
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if cc:
    exe = work/"balanced"
    subprocess.run([cc, "-O3", "-std=c++17", "-I", str(work), "-x", "c++",
                    "-", "-o", str(exe)], input=src, text=True, check=True, timeout=45)
    subprocess.run([str(exe), "0", "212"], check=True, timeout=253)
else:
    print("No native C++ compiler. Class counts and rank were computed; no residues screened.")
```
