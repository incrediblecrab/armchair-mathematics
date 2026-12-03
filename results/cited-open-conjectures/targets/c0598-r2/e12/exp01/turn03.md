```python
import itertools
import shutil
import struct
import subprocess
import tempfile
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path

# Regenerate and audit in one invocation: no checkpoint from another turn is needed.
src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <unordered_set>
#include <vector>
using namespace std;
using G=array<uint16_t,15>;
int B(int i){return 1<<i;}
int I(int s){return __builtin_ctz((unsigned)s);}
int D(int s){return __builtin_popcount((unsigned)s);}
int reach(const G& a,int dom){
    if(!dom)return 0;
    int q=dom&-dom,seen=q;
    while(q){int v=I(q);q&=q-1;int f=a[v]&dom&~seen;q|=f;seen|=f;}
    return seen;
}
struct Hash{
    size_t operator()(const G& a)const{
        uint64_t h=1469598103934665603ULL;
        for(auto x:a)h=(h^x)*1099511628211ULL;
        return h;
    }
};
using Set=unordered_set<G,Hash>;
struct P{int k=0;array<int,15> c{};};
struct Canon{
    const G& a;int n;G best;
    bool twins(int i,int j){return !((a[i]^a[j])&~(B(i)|B(j)));}
    void visit(P p){
        while(p.k<n){
            P old=p;
            for(int h=0;h<old.k && p.k<n;h++){
                P q;
                for(int j=0;j<p.k;j++){
                    int m=p.c[j];
                    if(!(m&(m-1))){q.c[q.k++]=m;continue;}
                    int bins[6]={},used=0;
                    for(int s=m;s;s&=s-1){
                        int d=D(a[I(s)]&old.c[h]);
                        bins[d]|=s&-s;used|=B(d);
                    }
                    for(;used;used&=used-1)q.c[q.k++]=bins[I(used)];
                }
                p=q;
            }
            if(p.k==old.k)break;
        }
        int target=-1,small=16;
        for(int j=0;j<p.k;j++){
            int m=p.c[j],sz=D(m);
            if(sz<2 || sz>=small)continue;
            for(int s=m&(m-1);s;s&=s-1)
                if(!twins(I(m),I(s))){target=j;small=sz;break;}
        }
        if(target<0){
            int pos[15],lab[15],k=0;G key{};
            for(int j=0;j<p.k;j++)for(int s=p.c[j];s;s&=s-1){
                lab[k]=I(s);pos[I(s)]=k++;
            }
            for(int i=0;i<n;i++)for(int s=a[lab[i]];s;s&=s-1)
                key[i]|=B(pos[I(s)]);
            best=min(best,key);return;
        }
        int tried=0;
        for(int s=p.c[target];s;s&=s-1){
            int v=I(s);bool skip=false;
            for(int u=tried;u;u&=u-1)if(twins(v,I(u))){skip=true;break;}
            if(skip)continue;
            tried|=B(v);P q;
            for(int j=0;j<p.k;j++){
                if(j==target){q.c[q.k++]=B(v);q.c[q.k++]=p.c[j]^B(v);}
                else q.c[q.k++]=p.c[j];
            }
            visit(q);
        }
    }
    G run(){best.fill(65535);P p;p.c[p.k++]=B(n)-1;visit(p);return best;}
};
struct Filter{
    const G& a;int full;vector<int>& ts;
    void walk(int f,int v,int path,int blocked,int len){
        int ban=blocked|a[v]|B(v);
        if(len>=3 && f<v){
            int anti=full&~ban,ends=B(f)|B(v);
            int comps[8],nc=0;
            if(len==3){
                for(int s=anti;s;){
                    int q=s&-s,c=q;
                    while(q){int i=I(q);q&=q-1;int b=a[i]&s&~c;c|=b;q|=b;}
                    s^=c;if(c&(c-1))comps[nc++]=c;
                }
            }
            if(nc || (len==4 && anti) || len==5)
                ts.erase(remove_if(ts.begin(),ts.end(),[&](int t){
                    int x=t&path;
                    if(!(x&ends) || (x&(x-1)))return false;
                    if(len==5)return true;
                    if(len==4)return (t&anti)!=0;
                    for(int i=0;i<nc;i++)if((t&comps[i]) && (comps[i]&~t))return true;
                    return false;
                }),ts.end());
        }
        if(len<5)for(int s=a[v]&~blocked&~path;s && !ts.empty();s&=s-1)
            walk(f,I(s),path|(s&-s),ban,len+1);
    }
};
void extend(const G& a,int n,Set& next){
    int full=B(n)-1,available=0,d[15],ns[15]={},noncut=0,md=15,mins=0;
    for(int i=0;i<n;i++){
        d[i]=D(a[i]);if(d[i]<5)available|=B(i);
        int rem=full^B(i);
        if(reach(a,rem)==rem){
            noncut|=B(i);
            if(d[i]<md){md=d[i];mins=0;}
            if(d[i]==md)mins|=B(i);
        }
    }
    for(int i=0;i<n;i++)for(int s=a[i];s;s&=s-1)ns[i]+=d[I(s)];
    vector<int> ts;
    for(int t=available;t;t=(t-1)&available){
        int k=D(t);
        if(k>5 || k>md+1 || (k==md+1 && (mins&~t)))continue;
        if(k>=md){
            int z=k;
            for(int s=t;s;s&=s-1)z+=d[I(s)];
            bool skip=false;
            for(int s=noncut;s;s&=s-1){
                int v=I(s),adj=(t>>v)&1;
                if((k!=1 || !adj) && d[v]+adj==k &&
                   ns[v]+D(a[v]&t)+adj*k<z){skip=true;break;}
            }
            if(skip)continue;
        }
        ts.push_back(t);
    }
    Filter F{a,full,ts};
    for(int i=0;i<n && !ts.empty();i++)F.walk(i,i,B(i),0,1);
    for(int t:ts){
        G b=a;b[n]=t;
        for(int s=t;s;s&=s-1)b[I(s)]|=B(n);
        next.insert(Canon{b,n+1,{}}.run());
    }
}
bool resistant(const G& a){
    int c[15],w[15][15],q[15][15],p[15][15],full=B(15)-1;
    for(int i=0;i<15;i++)c[i]=a[i]|B(i);
    for(int i=0;i<15;i++)for(int j=0;j<15;j++){
        w[i][j]=full&~(c[i]|c[j]);if(!w[i][j])return false;
    }
    int lo[256]={},hi[128]={};
    for(int s=1;s<256;s++)lo[s]=lo[s&(s-1)]|c[I(s)];
    for(int s=1;s<128;s++)hi[s]=hi[s&(s-1)]|c[I(s)+8];
    for(;;){
        for(int i=0;i<15;i++)for(int j=0;j<15;j++)
            p[i][j]=lo[w[i][j]&255]|hi[w[i][j]>>8];
        for(int i=0;i<15;i++)for(int j=0;j<15;j++){
            int x=full;for(int s=c[i];s&&x;s&=s-1)x&=p[I(s)][j];
            q[i][j]=x;
        }
        bool ch=false;
        for(int i=0;i<15;i++)for(int j=0;j<15;j++){
            int x=w[i][j];for(int s=c[j];s&&x;s&=s-1)x&=q[i][I(s)];
            if(!x)return false;
            ch|=w[i][j]!=x;w[i][j]=x;
        }
        if(!ch)return true;
    }
}
int main(){
    vector<G> layer(1,G{});
    for(int n=1;n<15;n++){
        Set next;next.reserve(n>=9?160000:1024);
        for(const auto& a:layer)extend(a,n,next);
        layer.assign(next.begin(),next.end());
        if(n>=13)cout<<"catalog "<<n+1<<" "<<layer.size()<<endl;
        if(n==13)assert(layer.size()==145253);
        if(n==14)assert(layer.size()==146239);
    }
    vector<G> hard;
    for(const G& a:layer)if(resistant(a))hard.push_back(a);
    sort(hard.begin(),hard.end());assert(hard.size()==5);
    ofstream out("five",ios::binary);
    for(const G& a:hard)out.write((const char*)a.data(),30);
    out.close();return !out;
}
"""

def read_five():
    cc = next(s for s in ("c++", "g++", "clang++") if shutil.which(s))
    with tempfile.TemporaryDirectory(prefix="order15-audit-", dir=".") as name:
        subprocess.run([cc, "-O3", "-march=native", "-std=c++17", "-x", "c++",
                        "-", "-o", "regen"], cwd=name, input=src, text=True, check=True)
        subprocess.run(["./regen"], cwd=name, check=True)
        return list(struct.iter_unpack("=15H", (Path(name) / "five").read_bytes()))

graphs = read_five()
assert len(graphs) == 5

def eb(i, j):
    i, j = sorted((i, j))
    return 1 << (j * (j - 1) // 2 + i)

paths = {sum(eb(i, j) for i, j in zip(p, p[1:]))
         for p in itertools.permutations(range(6))}
assert len(paths) == 360
patterns = defaultdict(set)
for p in paths:
    patterns[p & 1023].add(p >> 10)

def induced(a, b):
    return sum(eb(i, j) for j, v in enumerate(b)
               for i, u in enumerate(b[:j]) if a[v] & (1 << u))

def legal(a):
    assert not any(induced(a, b) in paths for b in itertools.combinations(range(15), 6))
    live = [s for s in range(1, 1 << 15) if s.bit_count() <= 6]
    for k in (4, 5):
        for b in itertools.combinations(range(15), k):
            pats = patterns[induced(a, b)]
            if k == 4:
                pats = {p & 15 for p in pats if p & 16}
            if pats:
                support = sum(1 << v for v in b)
                bad = {sum(1 << v for i, v in enumerate(b) if p & (1 << i)) for p in pats}
                live = [s for s in live if (s & support) not in bad]
    return live

def solve(a, opening=None):
    n = len(a)
    full = (1 << 15) - 1
    closed = [v | (1 << i) for i, v in enumerate(a)]
    moves = [[j for j in range(n) if m & (1 << j)] for m in closed]
    pairs = list(itertools.combinations_with_replacement(range(n), 2))
    index = {p: i for i, p in enumerate(pairs)}
    dst = [sorted({index[tuple(sorted((u, v)))] for u in moves[i] for v in moves[j]})
           for i, j in pairs]
    won = [(closed[i] | closed[j]) & full for i, j in pairs]

    @lru_cache(None)
    def all_replies_lose(mask):
        return sum(1 << r for r in range(15) if not (closed[r] & full & ~mask))

    depth = 1
    while True:
        if opening is not None and won[index[opening]] == full:
            return depth, 0
        pred = [all_replies_lose(m) for m in won]
        new = won.copy()
        for i, choices in enumerate(dst):
            for j in choices:
                new[i] |= pred[j]
                if new[i] == full:
                    break
        if new == won:
            return None, min((full ^ m).bit_count() for m in won)
        won = new
        depth += 1

totals = Counter()
for i, a in enumerate(graphs, 1):
    _, min_safe = solve(a)
    assert min_safe >= 1
    tlist = legal(a)
    hist = Counter()
    for t in tlist:
        aug = [m | ((1 << 15) if t & (1 << j) else 0) for j, m in enumerate(a)]
        aug.extend((t | (1 << 16), 1 << 15))
        turns, _ = solve(aug, (16, 16))
        hist[turns] += 1
    totals.update(hist)
    print("H", i, "adjacency masks", *a, "min safe starts", min_safe,
          "legal footprints", len(tlist), "turn histogram", dict(hist), flush=True)
assert sum(totals.values()) == 41 and None not in totals
print("All three start at g; capture-turn histogram:", dict(sorted(totals.items())))
```
