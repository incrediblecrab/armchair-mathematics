```python
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import hashlib
import subprocess
import numpy as np

start = monotonic()

def prepare(path):
    pc = np.zeros(1 << 21, dtype=np.uint8)
    for j in range(21):
        pc[1 << j:2 << j] = 1 + pc[:1 << j]

    z0 = np.arange(1 << 17, dtype=np.int32)
    D = np.zeros_like(z0)
    for j in range(1, 18):
        D = np.maximum(D, 2*pc[z0 & ((1 << j)-1)].astype(np.int32)-j)
    ids = np.sort(np.concatenate([
        9*z0[(D >= 2*u) & (D+17-2*pc[z0].astype(np.int32) >= 2*v)] + 3*u+v
        for u in range(3) for v in range(3)
    ]))
    z, u, v = ids//9, ids%9//3, ids%3
    m = ((1 << (2-u))-1) | (z << 2) | (((1 << v)-1) << 19)
    size = pc[m].astype(np.int32)
    w = (1+(u == 1).astype(np.int32))*(1+(v == 1).astype(np.int32))
    def cut(k):
        return (pc[m & ((1 << k)-1)] >= k//2+1) & (pc[m >> (k+1)] <= (20-k)//2-1)
    A, B, C = map(cut, (10, 8, 12))
    assert len(m) == 470680 and w[A].sum() == 297992

    F = np.zeros((1 << 21, 2), dtype=np.int64)
    F[m, A.astype(np.int32)] = (w.astype(np.int64) << 22)+1
    edges = [[] for _ in range(22)]
    for j in range(19, -1, -1):
        a = np.arange(1 << 19, dtype=np.int32)
        a = ((a >> j) << (j+2)) | (1 << j) | (a & ((1 << j)-1))
        k = pc[a & ((2 << j)-1)]
        for t in range(1, j+2):
            ix = a[k == t]
            if len(ix):
                edges[t].append((ix, 1 << j))
    for group in edges:
        for ix, delta in group:
            F[ix] += F[ix+delta]
    del edges
    take = np.zeros((2048, 22), dtype=np.int32)
    bit = np.arange(2048, dtype=np.int32)
    for k in range(1, 22):
        take[:, k] = take[:, k-1] | (bit & -bit)
        bit &= bit-1
    def first(x, k):
        lo = x & 1023
        return take[lo, k] | (take[x >> 10, np.maximum(0, k-pc[lo].astype(np.int32))] << 10)
    deg = np.zeros((len(m), 2), dtype=np.int64)
    for t in np.unique(size):
        allowed = (m ^ ((1 << 21)-1)) | first(m, np.maximum(1, size+t-20))
        deg += F[first(allowed, t)]
    cnt, wt = deg & ((1 << 22)-1), deg >> 22
    assert cnt[A, 0].sum() == cnt[~A, 1].sum() == 9404117038
    assert not cnt[A, 1].any()
    assert (w[A]*wt[A, 0]).sum() == (w[~A]*wt[~A, 1]).sum() == 31123301890
    cols = (ids, m, w, A.astype(int)+2*B.astype(int)+4*C.astype(int),
            cnt[:, 0], wt[:, 0], cnt[:, 1], wt[:, 1])
    np.column_stack(cols).astype("<i4").tofile(path/"profiles")
    print("Regenerated degree-checked unrestricted instance in this run.", flush=True)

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
#include <tuple>
#include <vector>
using namespace std;
using U=uint64_t;
using Clock=chrono::steady_clock;
struct Row {int id,m,w,f,oc,ow,ac,aw;};
struct Query {short ix[2][12]{}; int n[2]{};};
constexpr int N=21,M=(1<<N)-1,W=8,L=22*22;
struct alignas(32) Block {U b[W]{};};
struct Group {int cost; vector<int> members;};
vector<Row> v;
vector<Query> q;
vector<int> res,anc,outs,packed,page,offset;
vector<vector<Block>> pred;
vector<Block> live;
vector<Group> groups;
int remaining;

int rev(int m){
    int r=0;
    for(int j=0;j<N;++j) r=r*2+((m>>j)&1);
    return r;
}
int key(int s,int j,int k){return s*L+22*j+k;}
void make_query(int i){
    for(int s=0;s<2;++s){
        int m=s?rev(M^v[i].m):v[i].m,h=0;
        for(int j=1;j<=N;++j){
            h+=(m>>(j-1))&1;
            if(((m>>(j-1))&3)==1 && h>=2){
                int &n=q[i].n[s];
                assert(n<12);
                q[i].ix[s][n++]=key(s,j,j+1-h);
            }
        }
    }
}
void rebuild(){
    packed.clear();
    for(int i:outs) if(res[i]) packed.push_back(i);
    int pages=(packed.size()+W*64-1)/(W*64);
    pred.assign(2*L,vector<Block>(pages));
    live.assign(pages,{});
    for(int k=0;k<(int)packed.size();++k){
        int i=packed[k], p=k/(64*W), word=k/64%W;
        U bit=U(1)<<(k%64);
        page[i]=p;offset[i]=k%(64*W);
        live[p].b[word]|=bit;
        for(int s=0;s<2;++s){
            int m=s?rev(M^v[i].m):v[i].m,h=0;
            for(int j=1;j<=N;++j){
                h+=(m>>(j-1))&1;
                pred[key(s,j,h)][p].b[word]|=bit;
            }
        }
    }
    for(int s=0;s<2;++s) for(int j=1;j<=N;++j) for(int t=1;t<=j;++t){
        auto &a=pred[key(s,j,t)], &b=pred[key(s,j,t-1)];
        for(int p=0;p<pages;++p) for(int k=0;k<W;++k) a[p].b[k]|=b[p].b[k];
    }
}
inline Block filter(Block b,int i,int p){
    Block c=b;
    const Query &z=q[i];
    for(int s=0;s<2;++s){
        Block &a=s?c:b;
        for(int k=0;k<z.n[s];++k){
            const auto &t=pred[z.ix[s][k]][p];
            for(int j=0;j<W;++j) a.b[j]&=t.b[j];
        }
    }
    for(int j=0;j<W;++j) b.b[j]|=c.b[j];
    return b;
}
inline bool nonempty(const Block &a){
    U u=0; for(U b:a.b) u|=b; return u!=0;
}
// Independent certificate verifier: use original IDs, not the bitmap oracle.
bool walk_conflict(int i,int j){
    int a=v[i].id,b=v[j].id,x=a/9,y=b/9,h=0,d=0;
    for(int t=0;t<17;++t){
        h+=((x>>t)&1)+((y>>t)&1)-1;
        d=max(d,h);
    }
    return d<(a%9)/3+(b%9)/3 || d-h<a%3+b%3;
}
void verify(const char *file){
    ofstream out(file,ios::binary);
    vector<int> got(v.size()),record;
    int64_t pairs=0; int cost=0,n=0;
    auto emit=[&](int c,const vector<int>& g){
        assert(c>0 && !g.empty());
        record={c,(int)g.size()};
        for(int a=0;a<(int)g.size();++a){
            int i=g[a];
            got[i]+=c;record.push_back(v[i].id);
            for(int b=0;b<a;++b){assert(walk_conflict(i,g[b]));++pairs;}
        }
        out.write((char*)record.data(),4*record.size());cost+=c;++n;
    };
    for(const auto &g:groups) emit(g.cost,g.members);
    assert(cost==297992);
    int gap=0,runner=0,rn=0;
    for(int i:outs) if(res[i]){
        assert(res[i]>0);
        emit(res[i],{i});
        gap+=res[i];runner+=(v[i].f&6)?res[i]:0;++rn;
    }
    for(int i=0;i<(int)v.size();++i) assert(got[i]==v[i].w);
    out.close();assert(out.good());
    cout<<file<<": verified cover cost "<<cost<<", groups "<<n
        <<", checked pairs "<<pairs<<", residual profiles/weight/runner-weight "
        <<rn<<"/"<<gap<<"/"<<runner<<endl;
}

struct Fast {uint8_t lo,hi,u,v; int8_t nlo,n;};
vector<Fast> fastv;
uint8_t d8[256][256];
void init_fast(){
    for(int i=0;i<256;++i) for(int j=0;j<256;++j){
        int h=0,d=0;
        for(int k=0;k<8;++k){h+=((i>>k)&1)+((j>>k)&1)-1;d=max(d,h);}
        d8[i][j]=d;
    }
    for(auto &r:v){
        int z=r.id/9;
        fastv.push_back({uint8_t(z),uint8_t(z>>8),uint8_t(r.id%9/3),uint8_t(r.id%3),
                         int8_t(__builtin_popcount(z&255)),int8_t(__builtin_popcount(z))});
    }
}
inline bool bad(int i,int j){
    const auto &a=fastv[i], &b=fastv[j];
    int h=a.n+b.n-17;
    int d=max({int(d8[a.lo][b.lo]),a.nlo+b.nlo-8+d8[a.hi][b.hi],h});
    return d<max(a.u+b.u,h+a.v+b.v);
}
uint64_t mix(uint64_t a){
    a+=0x9e3779b97f4a7c15ULL;
    a=(a^(a>>30))*0xbf58476d1ce4e5b9ULL;
    a=(a^(a>>27))*0x94d049bb133111ebULL;
    return a^(a>>31);
}
int main(int argc,char **argv){
    auto start=Clock::now();
    auto elapsed=[&](){return chrono::duration<double>(Clock::now()-start).count();};
    double limit=atoi(argv[1]);
    ifstream input("profiles",ios::binary);Row r;
    while(input.read((char*)&r,sizeof(r))) v.push_back(r);
    assert(v.size()==470680 && sizeof(Row)==32);
    int nv=v.size();
    q.resize(nv);res.resize(nv);page.resize(nv);offset.resize(nv);
    for(int i=0;i<nv;++i){
        make_query(i);res[i]=v[i].w;
        ((v[i].f&1)?anc:outs).push_back(i);
    }
    sort(anc.begin(),anc.end(),[](int i,int j){
        auto f=[](int k){return make_tuple(v[k].ow,v[k].oc,v[k].id);};
        return f(i)<f(j);
    });
    sort(outs.begin(),outs.end(),[](int i,int j){
        auto f=[](int k){return make_tuple(!(v[k].f&6),v[k].ow+v[k].aw,v[k].id);};
        return f(i)<f(j);
    });
    remaining=outs.size();rebuild();
    vector<int> idx,g;
    vector<Block> cand;
    int processed=0;
    for(int a:anc){
        if(remaining && 4LL*remaining<3LL*(int)packed.size()) rebuild();
        idx.clear();cand.clear();
        if(v[a].oc && remaining){
            for(int p=0;p<(int)live.size();++p){
                Block b=filter(live[p],a,p);
                if(nonempty(b)){idx.push_back(p);cand.push_back(b);}
            }
        }
        while(res[a]){
            g.clear();g.push_back(a);
            for(int l=0;l<(int)idx.size();++l){
                int p=idx[l];Block b=cand[l];
                for(int t=0;t<W;++t) b.b[t]&=live[p].b[t];
                if(!nonempty(b)) continue;
                for(int k=1;k<(int)g.size();++k){
                    b=filter(b,g[k],p);if(!nonempty(b)) break;
                }
                for(int t=0;t<W;++t) while(b.b[t]){
                    int k=__builtin_ctzll(b.b[t]),o=packed[(p*W+t)*64+k];
                    assert(res[o]>0);
                    g.push_back(o);b.b[t]&=b.b[t]-1;b=filter(b,o,p);
                }
            }
            int c=res[a];for(int j:g)c=min(c,res[j]);
            groups.push_back({c,g});
            for(int j:g){
                res[j]-=c;
                if(j!=a && !res[j]){
                    int k=offset[j];live[page[j]].b[k/64]&=~(U(1)<<(k%64));--remaining;
                }
            }
        }
        if(++processed%60000==0) cout<<"anchors processed "<<processed<<", seconds "<<elapsed()<<endl;
    }
    verify("greedy.bin");
    if(!remaining || elapsed()+3>=limit) return 0;

    // Fixed anchor copies: replace a sole blocking outsider and move it
    // into a different group that conflicts with every one of its members.
    pred.clear();q.clear();init_fast();
    vector<Group> copies;
    copies.reserve(297992);
    for(const auto &g:groups) for(int k=0;k<g.cost;++k) copies.push_back({1,g.members});
    groups.swap(copies);copies.clear();
    int n=groups.size();assert(n==297992);
    vector<int> missing;
    for(int i:outs) if(res[i]) missing.push_back(i);
    sort(missing.begin(),missing.end(),[](int i,int j){
        return tie(v[i].aw,v[i].id)<tie(v[j].aw,v[j].id);
    });
    vector<int> tested(nv,-1),suggest(nv,-1);
    int improved=0,direct=0,swaps=0,round=0;
    while(elapsed()+2<limit){
        int prev=improved;
        for(int i:missing){
            if(elapsed()+2>=limit) break;
            while(res[i] && elapsed()+2<limit){
                int t=mix(i+uint64_t(round)*nv+res[i])%n;
                int chosen=-1,which=-1,dest=-1,trials=0;
                for(int k=0;k<n;++k, t=(t+1==n?0:t+1)){
                    if((k&1023)==0 && elapsed()+2>=limit) break;
                    auto &g=groups[t].members;
                    if(!bad(i,g[0])) continue;
                    int at=-1;
                    for(int l=1;l<(int)g.size();++l) if(!bad(i,g[l])){
                        if(at>=0 || g[l]==i){at=-2;break;} at=l;
                    }
                    if(at==-2) continue;
                    if(at==-1){chosen=t;break;}
                    int y=g[at];
                    if(tested[y]==round || trials>=120) continue;
                    ++trials;
                    auto fits=[&](int col){
                        for(int j:groups[col].members) if(!bad(y,j)) return false;
                        return true;
                    };
                    int dd=suggest[y];
                    if(dd<0 || !fits(dd)){
                        int u=mix(y+uint64_t(round)*nv)%n;
                        dd=-1;
                        for(int l=0;l<n;++l,u=(u+1==n?0:u+1)){
                            if(fits(u)){dd=u;break;}
                        }
                    }
                    if(dd<0){tested[y]=round;continue;}
                    assert(dd!=t);suggest[y]=dd;chosen=t;which=at;dest=dd;break;
                }
                if(chosen<0) break;
                if(which<0){groups[chosen].members.push_back(i);++direct;}
                else{
                    groups[dest].members.push_back(groups[chosen].members[which]);
                    groups[chosen].members[which]=i;++swaps;
                }
                --res[i];++improved;
            }
        }
        ++round;
        if(improved==prev) break;
    }
    cout<<"repair: direct "<<direct<<", single ejections "<<swaps<<", seconds "<<elapsed()<<endl;
    if(improved) verify("repaired.bin");
}
'''
with TemporaryDirectory(prefix="iu21-") as tmp:
    path = Path(tmp)
    prepare(path)
    (path/"cover.cpp").write_text(src)
    subprocess.run(["c++", "-std=c++17", "-O3", "-march=native", "cover.cpp", "-o", "cover"],
                   cwd=path, check=True)
    subprocess.run(["./cover", str(max(1, int(280-(monotonic()-start))))], cwd=path, check=True)
    for name in ("greedy.bin", "repaired.bin"):
        if (path/name).exists():
            with (path/name).open("rb") as f:
                print(name, "SHA-256", hashlib.file_digest(f, "sha256").hexdigest())
```
