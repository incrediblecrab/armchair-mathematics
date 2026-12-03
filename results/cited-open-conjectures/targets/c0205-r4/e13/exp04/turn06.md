```python
from collections import Counter, deque
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

seed = (356,712,1283,534,108,89,51,12803,9733,3210,6420,13352,10448,6560)

# Regression for the cache fix on the actual 14-vertex quotient. Compare its
# split-network saturation masks to minimum separators found without flow.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def bfs(a, s, t, blocked=0):
    parent = {s: None}
    q = deque([s])
    while q and t not in parent:
        i = q.popleft()
        for j in bits(a[i] & ~blocked):
            if j not in parent:
                parent[j] = i
                q.append(j)
    if t not in parent:
        return None
    p = []
    while t is not None:
        p.append(t)
        t = parent[t]
    return p[::-1]

counts, correct, old, sample = Counter(), 0, 0, None
for r, m in enumerate(seed):
    for c in bits(m):
        g = list(seed)
        g[r] ^= 1 << c
        a = [1 << (i+14) for i in range(14)] + [
            (z & ~(1 << r)) if i != c else 0 for i,z in enumerate(g)
        ]
        f = 0
        while (p := bfs(a, r+14, c)) is not None:
            for i,j in zip(p,p[1:]):
                assert a[i] >> j & 1 and not (a[j] >> i & 1)
                a[i] ^= 1 << j
                a[j] |= 1 << i
            f += 1
        counts[f] += 1
        sat = {i for i in range(14) if not (a[i] & (1 << (i+14)))}
        wrong = {i for i in range(14) if not a[i]}
        if f > 3:
            continue
        found = 0
        for S in combinations(sorted(set(range(14))-{r,c}), f):
            if bfs(g, r, c, sum(1 << v for v in S)) is not None:
                continue
            assert set(S) <= sat
            found += 1
            old += set(S) <= wrong
            if sample is None and not set(S) <= wrong:
                i = min(set(S)-wrong)
                sample = (r,c,S,i,tuple(bits(a[i])),i+14)
        assert found
        correct += found
print("Quotient controls only: detour flow histogram", sorted(counts.items()),
      "arc/minimum-separator pairs of order <=3: corrected/old", correct, old)
print("Regression (r,c,S,i,residual neighbors of input i,split output):",sample,flush=True)

# For the opposite-sheet family, isolate the contribution of separators
# that merely block travel between the sheets. For strong signings, a
# crossed base edge common to every crossed 4-matching certifies BOTH
# copies critical: a 3-cover after its removal separates the two sheets.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using M=uint32_t;using W=uint64_t;
constexpr M F=16383,SIG=8191;
M B(int i){return M(1)<<i;}
int ix(M x){return __builtin_ctz(x);}
int pc(M x){return __builtin_popcount(x);}
const M seed[]={356,712,1283,534,108,89,51,12803,9733,3210,6420,13352,10448,6560};
struct Edge{int u,v;};struct Sw{int u,v,x,y;};struct Cut{M u,v;int flags;};
using Tab=array<vector<Cut>,4>;
vector<Edge> h;
W low[64][64];
vector<Sw> switches(int lo){
    vector<Sw> out;
    for(int u=lo;u<lo+7;u++)for(int x=u+1;x<lo+7;x++)
    for(int v=lo;v<lo+7;v++)for(int y=lo;y<lo+7;y++)
        if((seed[u]&B(v))&&(seed[x]&B(y))&&u!=y&&x!=v&&v!=y&&
           !(seed[u]&B(y))&&!(seed[x]&B(v)))out.push_back({u,v,x,y});
    return out;
}
Tab table(Sw s){
    M a[14],n[16384]{};
    copy(seed,seed+14,a);
    for(auto e:h)a[e.u]^=B(e.v);
    a[s.u]^=B(s.v)|B(s.y);a[s.x]^=B(s.v)|B(s.y);
    array<unsigned char,65536> cost;cost.fill(4);
    for(M X=0;X<=F;X++){
        if(X)n[X]=n[X&(X-1)]|a[ix(X)];
        M bd=n[X]&~X,rest=F&~(bd|X);int d=pc(bd);
        if(d>3)continue;
        auto put=[&](M extra,int e){
            M Y=rest^extra;
            int k=(X>>7)|((Y&127)<<7)|((X!=0)<<14)|((Y!=0)<<15);
            cost[k]=min<int>(cost[k],d+e);
        };
        put(0,0);
        if(d<3)for(M z=rest;z;z&=z-1){
            M i=z&-z;put(i,1);
            if(d<2)for(M w=z^i;w;w&=w-1){
                M j=w&-w;put(i|j,2);
                if(d<1)for(M b=w^j;b;b&=b-1)put(i|j|(b&-b),3);
            }
        }
    }
    Tab res;
    for(int k=0;k<65536;k++)if(cost[k]<4){
        M u=0,v=0;
        for(int j=0;j<13;j++){
            if(k&B(h[j].u-7))u|=B(j);
            if(k&B(7+h[j].v))v|=B(j);
        }
        res[cost[k]].push_back({u,v,k>>14});
    }
    return res;
}
int main(){
    for(int i=7;i<14;i++)for(int j=0;j<7;j++)if(seed[i]&B(j))h.push_back({i,j});
    assert(h.size()==13);
    vector<M> matching;
    for(M m=0;m<=SIG;m++)if(pc(m)==4){
        M u=0,v=0;
        for(M z=m;z;z&=z-1){auto e=h[ix(z)];u|=B(e.u);v|=B(e.v);}
        if(pc(u)==4&&pc(v)==4)matching.push_back(m);
    }
    int pred[8192],impossible=0;
    for(M s=0;s<=SIG;s++){
        M common=SIG;bool found=false;
        for(M m:matching)if((s&m)==m){common&=m;found=true;}
        pred[s]=found?2*pc(common):-1;impossible+=!found;
    }
    for(int m=0;m<64;m++)for(int s=0;s<64;s++)low[m][s&m]|=W(1)<<s;
    vector<Tab> L,R;
    for(auto s:switches(0))L.push_back(table(s));
    for(auto s:switches(7))R.push_back(table(s));
    long long hist[27]{},total=0,pure=0;
    int least=8193,most=-1;
    for(auto &t:L)for(auto &u:R){
        W bad[128]{};
        for(int i=0;i<4;i++)for(int j=0;i+j<=3;j++)
        for(auto a:t[i])for(auto b:u[j]){
            if((a.flags|b.flags)!=3)continue;
            M on=(a.u&a.v)|(b.u&b.v),off=(a.u&b.v)|(b.u&a.v);
            if(on&off)continue;
            M mask=on|off,free=(SIG^mask)>>6;
            W word=low[mask&63][on&63];
            for(M sub=free;;sub=(sub-1)&free){
                bad[(on>>6)|sub]|=word;if(!sub)break;
            }
        }
        int count=0;
        for(int s=0;s<=int(SIG);s++)if(!(bad[s>>6]>>(s&63)&1)){
            assert(pred[s]>=0);++count;++hist[pred[s]];pure+=pred[s];
        }
        total+=count;least=min(least,count);most=max(most,count);
    }
    assert(total==9796096);
    long long actual=2LL*566048+4LL*1061340+6LL*1273608+8LL*798532;
    assert(pure<=actual);
    printf("Base 4-matchings %zu; signings without a crossed 4-matching %d/8192.\n",
           matching.size(),impossible);
    printf("Strong signings per switch pair min/max %d/%d. Pure-sheet critical score histogram:",least,most);
    for(int j=0;j<=26;j++)if(hist[j])printf(" %d:%lld",j,hist[j]);
    printf("\nAcross all strong graphs: heavy critical incidences %lld; certified by pure sheet cuts %lld; requiring other cuts %lld.\n",
           actual,pure,actual-pure);
}
'''
with TemporaryDirectory() as td:
    d = Path(td)
    (d / "pure.cpp").write_text(src)
    subprocess.run(["c++","-std=c++17","-O3",str(d/"pure.cpp"),"-o",str(d/"pure")],check=True)
    subprocess.run([str(d/"pure")],check=True,timeout=270)
```
