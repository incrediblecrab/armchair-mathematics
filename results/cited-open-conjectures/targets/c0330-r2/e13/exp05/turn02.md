```python
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
from functools import lru_cache
from itertools import combinations
import shutil
import subprocess
import numpy as np

saved = Path("/tmp/token_search_1tdc79i8/bases.npy")
if saved.is_file():
    bases = np.load(saved, allow_pickle=False).tolist()
else:
    # Regenerate the first pass if this invocation has a fresh filesystem.
    weights, children = [], []
    def bags(n, lo=0):
        if not n:
            yield ()
        else:
            for i in range(lo, len(weights)):
                if weights[i] > n:
                    break
                for rest in bags(n-weights[i], i):
                    yield (i,) + rest
    for n in range(1, 13):
        new = list(bags(n-1))
        weights.extend([n]*len(new))
        children.extend(new)
    def cycles(bag):
        cnt = Counter(bag)
        cnt[bag[0]] -= 1
        def rec(p):
            if len(p) == len(bag):
                if all(p <= q[i:]+q[:i] for q in (p, p[::-1])
                       for i,t in enumerate(q) if t == p[0]):
                    yield p
            else:
                for t in cnt:
                    if cnt[t]:
                        cnt[t] -= 1
                        yield from rec(p+(t,))
                        cnt[t] += 1
        yield from rec((bag[0],))
    bases = []
    for bag in bags(14):
        if len(bag) < 3:
            continue
        for c in cycles(bag):
            E = [(i,(i+1)%len(c)) for i in range(len(c))]
            def attach(v,t):
                for z in children[t]:
                    w = len(E)
                    E.append((v,w))
                    attach(w,z)
            for i,t in enumerate(c):
                attach(i,t)
            N = [0]*14
            for u,v in E:
                N[u] |= 1<<v
                N[v] |= 1<<u
            d = [v.bit_count() for v in N]
            if max(d)>11 or (sum(v*(v-1)//2 for v in d)
                  + sum(sorted((d[u]+d[v]-1 for u,v in E),reverse=True)[:4])
                  + 7 + 2*min(11,max(d)+4)) < 79:
                continue
            @lru_cache(None)
            def match(m):
                if not m:
                    return 0
                x = m & -m
                r = m ^ x
                opts = N[x.bit_length()-1] & r
                best = match(r)
                while opts and best < m.bit_count()//2:
                    b = opts & -opts
                    opts ^= b
                    best = max(best, 1+match(r^b))
                return best
            masks = [(1<<u)|(1<<v) for u,v in E]
            if all(match(16383^(a|b))>=4 for a,b in combinations(masks,2) if a&b):
                bases.append(masks)
            match.cache_clear()
assert len(bases)==90 and all(len(b)==14 for b in bases)

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using M=unsigned;
using G=array<M,18>;
constexpr M ALL=(1u<<18)-1;
int pc(M a){return __builtin_popcount(a);}
int ix(M a){return __builtin_ctz(a);}
M bit(int i){return 1u<<i;}
M pop(M &a){M b=a&-a; a-=b; return b;}

bool four(const G &g,M s){
    while(pc(s)>=4){
        M b=pop(s),t=s&g[ix(b)];
        while(pc(t)>=3){
            M c=pop(t),u=t&g[ix(c)];
            while(pc(u)>=2){
                M d=pop(u);
                if(u&g[ix(d)]) return true;
            }
        }
    }
    return false;
}
bool packed(const G &g){
    for(int i=0;i<18;i++){
        M m=(bit(i)-1)&~g[i];
        while(m){
            int j=ix(pop(m));
            if(!four(g,g[i]&g[j])) return false;
        }
    }
    return true;
}

array<int,4> C;
array<int,7> P;
bool path(const G &g,M unused,M next,int len){
    while(next){
        M x=pop(next);
        int i=ix(x);
        P[len]=i;
        if(len==6 || path(g,unused^x,(unused^x)&g[i],len+1)) return true;
    }
    return false;
}
bool centers(const G &g,M opts,M common,int len){
    if(pc(common)<11-len) return false;
    if(len==4) return path(g,common,common,0);
    while(pc(opts)>=4-len){
        int i=ix(pop(opts));
        C[len]=i;
        if(centers(g,opts&g[i],common&g[i],len+1)) return true;
    }
    return false;
}
bool target(const G &g){
    M eligible=0;
    for(int i=0;i<18;i++) if(pc(g[i])>=10) eligible|=bit(i);
    return centers(g,eligible,ALL,0);
}

// Canonical adjacency word by equitable refinement and individualization.
// When pins is a pair, its two vertices occupy the first two positions.
using Part=vector<M>;
bool twins(const G &g,int i,int j){
    return !((g[i]^g[j]) & ~(bit(i)|bit(j)));
}
string canonrec(const G &g,Part p){
    size_t old;
    do{
        old=p.size();
        Part splitters=p;
        for(M s:splitters){
            Part q;
            for(M c:p){
                if(!(c&(c-1))){ q.push_back(c); continue; }
                array<M,19> counts{};
                while(c){
                    M b=pop(c);
                    counts[pc(g[ix(b)]&s)]|=b;
                }
                for(M t:counts) if(t) q.push_back(t);
            }
            p.swap(q);
        }
    }while(old!=p.size());
    int choice=-1,small=19;
    Part q;
    for(M c:p){
        int i=ix(c);
        bool alike=true;
        for(M t=c&(c-1);t;) if(!twins(g,i,ix(pop(t)))){alike=false; break;}
        if(alike){
            while(c) q.push_back(pop(c));
        }else{
            if(pc(c)<small){small=pc(c); choice=int(q.size());}
            q.push_back(c);
        }
    }
    if(choice<0){
        string out;
        out.reserve(153);
        for(int i=0;i<18;i++) for(int j=0;j<i;j++)
            out.push_back((g[ix(q[i])]&q[j])?'1':'0');
        return out;
    }
    string best;
    M done=0,cell=q[choice];
    for(M t=cell;t;){
        M b=pop(t);
        bool skip=false;
        for(M u=done;u;) if(twins(g,ix(b),ix(pop(u)))){skip=true;break;}
        if(skip) continue;
        done|=b;
        Part r=q;
        r[choice]=b;
        r.insert(r.begin()+choice+1,cell^b);
        string a=canonrec(g,r);
        if(best.empty() || a<best) best=move(a);
    }
    return best;
}
string canon(const G &g,M pins=0){
    return canonrec(g,pins?Part{pins,ALL^pins}:Part{ALL});
}

long long raw=0,cap=0,budget=0,packing=0,freeHist=0;
long long distinct=0,freeDistinct=0,orbitTests=0,orbitOK=0,wins=0;
int bestFailed=154,bestRepaired=-1;
set<string> seen;
map<int,array<long long,4>> hist;
array<M,18> example{};
int exampleI=-1,exampleJ=-1,exampleEdges=-1;
void evaluate(G &g,const array<M,18> &tok,int e){
    ++packing;
    auto &h=hist[e];
    ++h[0];
    string key=canon(g);
    if(!seen.insert(key).second) {
        // Original freeness is invariant; count histories separately.
        if(!target(g)) ++freeHist;
        return;
    }
    ++distinct; ++h[1];
    if(target(g)) return;
    ++freeHist; ++freeDistinct; ++h[2];
    map<string,bool> repaired;
    int fail=0,ok=0,fi=-1,fj=-1;
    vector<string> witnesses;
    for(int i=0;i<18;i++) for(int j=0;j<i;j++) if(!(g[i]&bit(j))){
        string k=canon(g,bit(i)|bit(j));
        auto it=repaired.find(k);
        bool success;
        if(it==repaired.end()){
            ++orbitTests;
            g[i]|=bit(j); g[j]|=bit(i);
            success=target(g);
            g[i]^=bit(j); g[j]^=bit(i);
            repaired.emplace(move(k),success);
            if(success){
                ++orbitOK;
                string w=to_string(i)+","+to_string(j)+" C";
                for(int v:C) w+=" "+to_string(v);
                w+=" P";
                for(int v:P) w+=" "+to_string(v);
                witnesses.push_back(w);
            }
        }else success=it->second;
        if(success) ++ok;
        else{++fail;fi=i;fj=j;}
    }
    assert(ok+fail==153-e);
    bestRepaired=max(bestRepaired,ok);
    if(fail<bestFailed){
        bestFailed=fail; example=tok; exampleI=fi; exampleJ=fj;exampleEdges=e;
    }
    if(!fail){
        ++wins; ++h[3];
        cout<<"WIN e="<<e<<" token point-bitmasks:";
        for(M x:tok) cout<<" "<<x;
        cout<<"\n";
        for(auto &w:witnesses) cout<<w<<"\n";
        cout.flush();
    }
}

void base(array<M,18> t){
    for(int a=0;a<11;a++) for(int b=a+1;b<12;b++)
    for(int c=b+1;c<13;c++) for(int d=c+1;d<14;d++){
        t[14]=t[a];t[15]=t[b];t[16]=t[c];t[17]=t[d];
        G g{};
        array<M,14> inc{};
        int missing=0;
        for(int i=0;i<18;i++){
            for(M z=t[i];z;) inc[ix(pop(z))]|=bit(i);
            for(int j=0;j<i;j++) {
                if(t[i]&t[j]) ++missing;
                else {g[i]|=bit(j); g[j]|=bit(i);}
            }
        }
        array<int,14> deg;
        for(int z=0;z<14;z++) deg[z]=pc(inc[z]);
        for(int i=14;i<18;i++) for(int j=i+1;j<18;j++){
            raw+=144;
            if(*max_element(deg.begin(),deg.end())>11) continue;
            for(int x=0;x<14;x++) if(!(t[i]&bit(x)) && deg[x]<11){
                M la=g[i]&inc[x]&~bit(j);
                int initial=missing+pc(la);
                for(int y=0;y<14;y++) if(!(t[j]&bit(y)) && deg[y]+(y==x)<11){
                    ++cap;
                    M lb=g[j]&inc[y]&~bit(i);
                    bool mutual=(g[i]&bit(j)) &&
                                (x==y || (t[j]&bit(x)) || (t[i]&bit(y)));
                    int m=initial+pc(lb)+int(mutual);
                    if(m<79) continue;
                    ++budget;
                    G f=g;
                    f[i]^=la; f[j]^=lb;
                    for(M z=la;z;) f[ix(pop(z))]^=bit(i);
                    for(M z=lb;z;) f[ix(pop(z))]^=bit(j);
                    if(mutual){f[i]^=bit(j); f[j]^=bit(i);}
                    if(!packed(f)) continue;
                    auto u=t; u[i]|=bit(x);u[j]|=bit(y);
                    int check=0;
                    for(int v=0;v<18;v++) for(int w=0;w<v;w++){
                        bool adj=!(u[v]&u[w]);
                        assert(adj==bool(f[v]&bit(w)) && adj==bool(f[w]&bit(v)));
                        check+=adj;
                    }
                    assert(check==153-m);
                    evaluate(f,u,check);
                }
            }
        }
    }
}

int main(){
    G control{};
    for(int i=0;i<11;i++) for(int j=0;j<i;j++)
        if(j<4 || i==j+1){control[i]|=bit(j);control[j]|=bit(i);}
    assert(target(control));
    for(int i=0;i<11;i++) for(int j=0;j<i;j++) if(control[i]&bit(j)){
        auto z=control; z[i]^=bit(j);z[j]^=bit(i);
        assert(!target(z));
    }
    array<M,18> t{};
    int bases=0;
    while(cin>>t[0]){
        for(int i=1;i<14;i++) cin>>t[i];
        base(t); ++bases;
    }
    cout<<"bases "<<bases<<" enlargement_histories "<<raw
        <<" point_cap "<<cap<<" also_at_least_79_intersections "<<budget
        <<" also_all_nonedge_packings "<<packing<<"\n";
    cout<<"packed_distinct_hosts "<<distinct<<" target_free_histories "<<freeHist
        <<" target_free_distinct "<<freeDistinct<<" tested_full_nonedge_orbits "
        <<orbitTests<<" successful_orbits "<<orbitOK<<" saturated_hosts "<<wins<<"\n";
    for(auto [e,h]:hist)
        cout<<"e="<<e<<" packed_histories/distinct/free_distinct/wins "
            <<h[0]<<" "<<h[1]<<" "<<h[2]<<" "<<h[3]<<"\n";
    if(freeDistinct){
        cout<<"max_repaired_labeled_pairs "<<bestRepaired<<" min_failed_labeled_pairs "
            <<bestFailed<<" min_fail_example_edges "<<exampleEdges<<" tokens";
        for(M u:example) cout<<" "<<u;
        cout<<" failed_pair "<<exampleI<<" "<<exampleJ<<"\n";
    }
}
'''
with TemporaryDirectory(prefix="token_exec_") as tmp:
    exe = str(Path(tmp)/"search")
    subprocess.run([shutil.which("c++") or "g++","-x","c++","-std=c++17",
                    "-O3","-march=native","-o",exe,"-"],input=src,text=True,check=True)
    subprocess.run([exe],input="\n".join(" ".join(map(str,b)) for b in bases),
                   text=True,check=True,timeout=265)
```
