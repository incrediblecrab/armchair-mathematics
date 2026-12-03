```python
from itertools import combinations, product
from collections import Counter
import os, struct, subprocess, tempfile

D = (1, 2, 3)
C = [sum(1 << x for x in p) for p in combinations(range(5), 2)]
def orbits(n):
    ids, reps, lookup = {}, [], {}
    for xs in product(C, repeat=n):
        sig = tuple(sorted(sum(((x >> i) & 1) << j for j, x in enumerate(xs))
                           for i in range(5)))
        if sig not in ids:
            ids[sig] = len(reps)
            reps.append(xs)
        lookup[xs] = ids[sig]
    return reps, lookup
T, ti = orbits(3)
Q, qi = orbits(4)
tri = {t for t in product(D, repeat=3) if 2*max(t) <= sum(t) <= 7}
child = {}
for t in tri:
    i,j,h = t
    child[t] = [(u,v,w) for x,y,z in product(D, repeat=3)
                for u,v,w in [((i,x,y),(j,x,z),(h,y,z))]
                if u in tri and v in tri and w in tri]
good = {t: {n for n, xs in enumerate(T)
            if all(d-1 <= 2-(x&y).bit_count() <= d
                   for d,(x,y) in zip(t, combinations(xs,2)))} for t in tri}
ext = [[(ti[a,b,v], ti[a,c,v], ti[b,c,v]) for v in C] for a,b,c in T]
rounds = []
while True:
    rounds.append(sum(map(len, good.values())))
    ng = {t: {n for n in good[t]
              if all(any(p in good[u] and q in good[v] and r in good[w]
                         for p,q,r in ext[n]) for u,v,w in child[t])} for t in tri}
    if ng == good: break
    good = ng
print("triangles, tetrahedra, orbit rounds, survival histogram:",
      len(tri),sum(map(len, child.values())),rounds,sorted(Counter(map(len,good.values())).items()),flush=True)
assert len(Q) == 107
raw = bytearray()
for i,j in product(D, repeat=2):
    for x,y in product(D, repeat=2):
        for r in D:
            u,v = good.get((i,x,r),set()), good.get((j,y,r),set())
            seam = sum(1<<n for n,(a,b,f,l) in enumerate(Q)
                       if ti[a,f,l] in u and ti[b,f,l] in v)
            rows = []
            for a,b,f,l in Q:
                m = 0
                for c in C:
                    if ti[a,l,c] in u and ti[b,l,c] in v:
                        m |= 1<<qi[a,b,f,c]
                rows.append(m)
            for m in [seam,*rows]:
                raw.extend(struct.pack("=QQ",m & ((1<<64)-1),m>>64))

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <unordered_set>
#include <vector>
using namespace std;
struct Mask {uint64_t a,b;};
Mask uni(Mask x,Mask y){return {x.a|y.a,x.b|y.b};}
Mask seam[243],tab[243][14][256];
Mask advance(int action,Mask x){
    Mask v{0,0};
    for(int i=0;x.a;x.a>>=8,i++)v=uni(v,tab[action][i][x.a&255]);
    for(int i=8;x.b;x.b>>=8,i++)v=uni(v,tab[action][i][x.b&255]);
    return v;
}
int ed(int d){return 8*(2*d)+7-2*d;}
int A(int s){return ed(s/3+1);}
int B(int s){return ed(s%3+1);}
int key(int s,int ab,int fl){return 4096*s+64*ab+fl;}
struct Dist{
    int n,d[10][10];
    Dist(int n):n(n){for(int i=0;i<2*n;i++)for(int j=0;j<2*n;j++)d[i][j]=(i==j?0:7);}
    void link(int u,int v,int e){
        for(int p=0;p<2;p++)for(int q=0;q<2;q++){
            int i=2*u+p,j=2*v+q;
            d[i][j]=d[j][i]=min(d[i][j],p==q?e/8:e%8);
        }
    }
    bool solve(){
        for(int k=0;k<2*n;k++)for(int i=0;i<2*n;i++)for(int j=0;j<2*n;j++)
            d[i][j]=min(d[i][j],d[i][k]+d[k][j]);
        for(int i=0;i<n;i++)if(d[2*i][2*i+1]<7)return false;
        return true;
    }
    int pair(int u,int v){return 8*d[2*u][2*v]+d[2*u][2*v+1];}
};
struct Trans{array<int,27> dest; int ends=-1;};
vector<Trans> tr;
int fst;
Trans& transitions(int m){
    Trans &z=tr[m];
    if(z.ends!=-1)return z;
    z.dest.fill(-1);z.ends=0;
    int s=m/4096,ab=m/64%64,fl=m%64;
    for(int r=1;r<=3;r++)
        if(fl/8+ed(r)%8>=7 && fl%8+ed(r)/8>=7)z.ends|=1<<(r-1);
    Dist base(5);
    base.link(0,1,ab);base.link(2,3,fl);
    base.link(0,2,A(fst));base.link(1,2,B(fst));
    base.link(0,3,A(s));base.link(1,3,B(s));
    for(int t=0;t<9;t++)for(int r=1;r<=3;r++){
        Dist g=base;
        g.link(0,4,A(t));g.link(1,4,B(t));g.link(3,4,ed(r));
        if(!g.solve())continue;
        assert(g.pair(0,2)==A(fst)&&g.pair(1,2)==B(fst));
        assert(g.pair(0,4)==A(t)&&g.pair(1,4)==B(t));
        z.dest[3*t+r-1]=key(t,g.pair(0,1),g.pair(2,4));
    }
    return z;
}
struct Key{
    Mask x;int m;
    bool operator==(const Key& k)const{return m==k.m && x.a==k.x.a && x.b==k.x.b;}
};
uint64_t mix(uint64_t x){
    x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);
}
struct Hash{size_t operator()(const Key& k)const{return mix(k.x.a)^mix(k.x.b+127)^mix(k.m);}};
struct Node{Key k;int parent,op,depth;};
int main(){
    setbuf(stdout,nullptr);
    for(int a=0;a<243;a++){
        Mask row[112]={};assert(fread(&seam[a],sizeof(Mask),1,stdin)==1);
        assert(fread(row,sizeof(Mask),107,stdin)==107);
        for(int i=0;i<14;i++)for(unsigned v=1;v<256;v++)
            tab[a][i][v]=uni(tab[a][i][v&(v-1)],row[8*i+__builtin_ctz(v)]);
    }
    for(int first:{0,1,2,4,5,8}){
        fst=first;tr.assign(9*4096,Trans());
        vector<Node> q;unordered_set<Key,Hash> seen;
        for(int s=0;s<9;s++)for(int r=1;r<=3;r++){
            Dist g(4);
            g.link(0,2,A(fst));g.link(1,2,B(fst));g.link(0,3,A(s));g.link(1,3,B(s));
            g.link(2,3,ed(r));
            if(!g.solve())continue;
            int op=3*s+r-1;
            q.push_back({{seam[27*fst+op],key(s,g.pair(0,1),g.pair(2,3))},-1,op,2});
        }
        int seeds=q.size(), mind=108,maxdepth=2;
        uint64_t closures=0,moves=0;
        size_t h=0;
        for(;h<q.size() && seen.size()<650000;h++){
            Node n=q[h];int s=n.k.m/4096;
            maxdepth=max(maxdepth,n.depth);
            Trans& z=transitions(n.k.m);
            if(n.depth>=3)for(int r=1;r<=3;r++)if(z.ends&(1<<(r-1))){
                closures++; Mask m=seam[27*fst+3*s+r-1];
                int pop=__builtin_popcountll(n.k.x.a&m.a)+__builtin_popcountll(n.k.x.b&m.b);
                mind=min(mind,pop);
                if(!pop){
                    vector<int> ops;
                    for(int i=h;i>=0;i=q[i].parent)ops.push_back(q[i].op);
                    reverse(ops.begin(),ops.end());
                    printf("FAIL first=(%d,%d)",fst/3+1,fst%3+1);
                    for(int i:ops)printf(" (nextA=%d,nextB=%d,prevRim=%d)",i/9+1,i/3%3+1,i%3+1);
                    printf(" seam=%d\n",r);return 0;
                }
            }
            for(int op=0;op<27;op++)if(z.dest[op]>=0){
                moves++;
                Key k{advance(27*s+op,n.k.x),z.dest[op]};
                if(seen.insert(k).second)q.push_back({k,(int)h,op,n.depth+1});
            }
        }
        printf("first=%d,%d %s seeds=%d eligible_seen=%zu processed=%zu max_processed_rim=%d closures=%llu min_orbits=%d moves=%llu\n",
            fst/3+1,fst%3+1,h==q.size()?"EXHAUSTED":"LIMIT",seeds,seen.size(),h,maxdepth,
            (unsigned long long)closures,mind,(unsigned long long)moves);
    }
}
'''
with tempfile.TemporaryDirectory(prefix="bipyramid-") as w:
    exe = os.path.join(w, "search")
    subprocess.run(["g++","-x","c++","-std=c++17","-O3","-","-o",exe],
                   input=src,text=True,check=True)
    subprocess.run([exe],input=raw,timeout=255,check=True)
```
