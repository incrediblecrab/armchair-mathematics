```python
from pathlib import Path
import tempfile, subprocess, shutil, importlib.util, json
from collections import Counter
import networkx as nx

wlist = list(Path(".").glob("p6-parked-*/engine.py"))
assert len(wlist) == 1
work = wlist[0].parent
exec(wlist[0].read_text())
print("canonical-labeling tools:", {s:shutil.which(s) for s in
      ("geng","nauty-geng","labelg","nauty-labelg","g++","clang++")},
      {s:bool(importlib.util.find_spec(s)) for s in ("pynauty","igraph")}, flush=True)

# Generate *all* connected subquartic P6-free graphs, not just extensions
# of a hard graph. Each connected graph has a non-cut vertex, and deleting
# it preserves both upper bounds. Deduplicate after every augmentation.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using M=uint32_t;
using G=array<M,28>;
int pc(M a){return __builtin_popcount(a);}
int ix(M b){return __builtin_ctz(b);}
M bit(int i){return M(1)<<i;}
using Part=vector<M>;
string canon(const G&g,int n,Part p){
    for(size_t j=0;j<p.size();){
        M s=p[j++]; Part q;
        bool split=false;
        for(M cell:p){
            if(!(cell&(cell-1))){q.push_back(cell);continue;}
            M buckets[29]={};
            for(M t=cell;t;t&=t-1)
                buckets[pc(g[ix(t)]&s)]|=t&-t;
            int k=0;
            for(M z:buckets)if(z){q.push_back(z);++k;}
            split|=k>1;
        }
        if(split){p.swap(q);j=0;}
    }
    int a=-1;
    for(int j=0;j<(int)p.size();++j)if(pc(p[j])>1&&
        (a<0||pc(p[j])<pc(p[a])))a=j;
    if(a<0){
        string key((n*(n-1)/2+7)/8,0);
        for(int i=1,jj=0;i<n;++i)for(int j=0;j<i;++j,++jj)
            if(g[ix(p[i])]&p[j])key[jj>>3]|=1<<(jj&7);
        return key;
    }
    string best; M done=0;
    for(M t=p[a];t;t&=t-1){
        M b=t&-t; int i=ix(b);bool twin=false;
        for(M d=done;d;d&=d-1)
            if(!((g[i]^g[ix(d)])&~(b|(d&-d)))){twin=true;break;}
        if(twin)continue;
        done|=b; Part q=p;q[a]^=b;q.insert(q.begin()+a,b);
        string s=canon(g,n,q);
        if(best.empty()||s<best)best=s;
    }
    return best;
}
G decode(const string&s,int n){
    G g={};
    for(int i=1,k=0;i<n;++i)for(int j=0;j<i;++j,++k)
        if((static_cast<unsigned char>(s[k>>3])>>(k&7))&1){
            g[i]|=bit(j);g[j]|=bit(i);
        }
    return g;
}
bool p6(const G&g,int u,M blocked,int depth){
    M t=g[u]&~blocked;
    if(depth==5)return t!=0;
    for(;t;t&=t-1)if(p6(g,ix(t),blocked|g[u]|bit(u),depth+1))return true;
    return false;
}
bool chordal(const G&g,M t){
    while(t){
        M old=t;
        for(M z=t;z;z&=z-1){
            int i=ix(z); M a=g[i]&t;bool clique=true;
            for(M b=a;b;b&=b-1)if((a&~(b&-b))&~g[ix(b)]){clique=false;break;}
            if(clique)t^=bit(i);
        }
        if(old==t)return false;
    }
    return true;
}
bool hard(const G&g,int n){
    M all=bit(n)-1,nb[28],T[28][28],U[28][28],V[28][28];
    for(int i=0;i<n;++i){
        nb[i]=g[i]|bit(i);
        if(chordal(g,all&~nb[i]))return false;
    }
    for(int i=0;i<n;++i)for(int j=0;j<n;++j)
        if(!(T[i][j]=all&~(nb[i]|nb[j])))return false;
    for(;;){
        for(int i=0;i<n;++i)for(int j=0;j<n;++j){
            M u=0;
            for(M t=T[i][j];t;t&=t-1)u|=nb[ix(t)];
            U[i][j]=u;
        }
        for(int i=0;i<n;++i)for(int j=0;j<n;++j){
            M v=all;
            for(M t=nb[i];t;t&=t-1)v&=U[ix(t)][j];
            V[i][j]=v;
        }
        bool ch=false;
        for(int i=0;i<n;++i)for(int j=0;j<n;++j){
            M u=T[i][j];
            for(M t=nb[j];t;t&=t-1)u&=V[i][ix(t)];
            if(!u)return false;
            ch|=u!=T[i][j];T[i][j]=u;
        }
        if(!ch)return true;
    }
}
int main(int argc,char**argv){
    int D=atoi(argv[1]),last=atoi(argv[2]);
    string prefix=argv[3];
    unordered_set<string> cur,nxt;cur.insert("");
    for(int n=1;n<=last && !cur.empty();++n){
        long long nh=0; ofstream f(prefix+"-"+to_string(n)+".txt");
        for(const auto&key:cur){
            G g=decode(key,n);
            if(hard(g,n)){
                ++nh;for(int j=0;j<n;++j)f<<g[j]<<(j+1==n?'\n':' ');
            }
            if(n==last)continue;
            M av=0;
            for(int j=0;j<n;++j)if(pc(g[j])<D)av|=bit(j);
            // Enumerate subsets of available vertices of sizes 1..D.
            auto add=[&](auto&&self,M s,M rem,int k)->void{
                if(s){
                    G b=g;b[n]=s;
                    for(M z=s;z;z&=z-1)b[ix(z)]|=bit(n);
                    bool bad=false;
                    for(int i=n;i>=0 && !bad;--i)bad=p6(b,i,bit(i),1);
                    if(!bad)nxt.insert(canon(b,n+1,{bit(n+1)-1}));
                }
                if(k<D)while(rem){
                    M u=rem&-rem;rem^=u;self(self,s|u,rem,k+1);
                }
            };
            add(add,0,av,0);
        }
        cout<<n<<" "<<cur.size()<<" "<<nh<<endl;
        cur.swap(nxt);nxt.clear();
    }
}
'''
(work/"bounded.cpp").write_text(src)
cc = shutil.which("g++") or shutil.which("clang++")
assert cc
subprocess.run([cc,"-std=c++17","-O3","-o",str(work/"bounded"),str(work/"bounded.cpp")],check=True)
atlas = Counter()
for H in nx.graph_atlas_g():
    if H and nx.is_connected(H) and max(dict(H.degree()).values()) <= 4:
        g = tuple(sum(1<<j for j in H[i]) for i in H)
        if not pathcounts(g)[-1]:
            atlas[len(g)] += 1
rows = []
p = subprocess.Popen([str(work/"bounded"),"4","23",str(work/"quartic-hard")],
                     stdout=subprocess.PIPE,text=True)
for line in p.stdout:
    n,total,hard = map(int,line.split())
    if n<=7: assert total == atlas[n],(n,total,atlas[n])
    rows.append((n,total,hard))
    print("order, connected subquartic P6-free, two-cop evasion:",n,total,hard,flush=True)
assert p.wait()==0
(work/"quartic-counts.json").write_text(json.dumps(rows))

# A trace of at least one neighbor of v must be nonempty by connectivity.
# Test all of them for every newly inventoried subquartic residual.
for h,total,nh in rows:
    if not nh: continue
    counts=Counter()
    for line in (work/f"quartic-hard-{h}.txt").read_text().splitlines():
        g=tuple(map(int,line.split()))
        assert game(g,h,2)[0]
        for s in extension_masks(g,True):
            if not s: continue
            dmin=max(1+s.bit_count(),max(a.bit_count()+((s>>i)&1) for i,a in enumerate(g)))
            orders=[n for n in (22,23) if dmin<=n-h-1]
            if not orders: continue
            result,depth,pos=game(extend(extend(g,s),1<<h),h,2)
            for n in orders: counts[n,result]+=1
            if result: print("viable subquartic rooted trace:",g,s,orders,flush=True)
    print("subquartic residual order, (host order,evades) trace counts:",h,dict(counts),flush=True)
```
