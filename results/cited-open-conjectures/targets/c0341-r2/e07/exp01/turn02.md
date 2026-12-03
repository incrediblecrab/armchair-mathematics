```python
import os, pickle, struct, subprocess, shutil

work = "/tmp/bipyramid-k2-yf6ss45t"
with open(os.path.join(work, "pal.pkl"), "rb") as f:
    sp, close, step, Q, colors = pickle.load(f)
assert len(Q) == 107 and sp == [(x,y) for x in (1,2,3) for y in (1,2,3)]
with open(os.path.join(work, "pal.bin"), "wb") as f:
    for s in range(9):
        for t in range(9):
            for r in (1,2,3):
                for v in [close[s,t,r], *step[s,t,r]]:
                    f.write(struct.pack("=QQ", v % (1<<64), v >> 64))

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <unordered_set>
#include <vector>
using namespace std;
struct Mask {
    uint64_t a,b;
    Mask operator|(Mask x) const {return {a|x.a,b|x.b};}
};
Mask filtermask[243],tab[243][14][256];
int ed(int d){return (2*d)*8+(7-2*d);}
int mn(int x,int y){return 8*min(x/8,y/8)+min(x%8,y%8);}
int joinp(int x,int y){
    return 8*min({7,x/8+y/8,x%8+y%8})+min({7,x/8+y%8,x%8+y/8});
}
bool ok(int x,int y){return x/8+y%8>=7 && x%8+y/8>=7;}
int A(int s){return ed(s/3+1);}
int B(int s){return ed(s%3+1);}
int key(int s,int ab,int fl){return (64*s+ab)*64+fl;}
struct Trans{array<int,27> dest; int seam=-1;};
vector<Trans> tr;
int firstsp;
Trans& transitions(int m){
    Trans &z=tr[m];
    if(z.seam!=-1)return z;
    z.dest.fill(-1); z.seam=0;
    int s=m/4096, ab=m/64%64, fl=m%64;
    for(int r=1;r<=3;r++)if(ok(fl,ed(r)))z.seam|=1<<(r-1);
    for(int t=0;t<9;t++)for(int r=1;r<=3;r++){
        int al=A(t),bl=B(t),ll=ed(r),bridge=joinp(al,bl);
        // Any new short odd cycle uses two of the three attachments.
        if(!ok(ab,bridge)||!ok(A(s),joinp(al,ll))||!ok(B(s),joinp(bl,ll)))continue;
        // A shortest new first-to-last route enters the new vertex once.
        int nfl=mn(joinp(fl,ll),mn(joinp(A(firstsp),al),joinp(B(firstsp),bl)));
        // In a valid extension new-to-apex distances equal the typed edges:
        // anything shorter would close against the complementary path.
        z.dest[3*t+r-1]=key(t,mn(ab,bridge),nfl);
    }
    return z;
}
Mask advance(int action,Mask x){
    Mask v{0,0};
    for(int i=0;x.a;x.a>>=8,i++)v=v|tab[action][i][x.a&255];
    for(int i=8;x.b;x.b>>=8,i++)v=v|tab[action][i][x.b&255];
    return v;
}
struct Key{
    Mask x; int m;
    bool operator==(const Key& k)const{return m==k.m && x.a==k.x.a && x.b==k.x.b;}
};
uint64_t mix(uint64_t x){
    x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);
}
struct Hash{size_t operator()(const Key& k)const{return mix(k.x.a)^mix(k.x.b+0x9e3779b97f4a7c15ULL)^mix(k.m);}};
struct Node{Key k;int parent,op,depth;};
int main(int argc,char**argv){
    setbuf(stdout,nullptr);
    FILE*f=fopen(argv[1],"rb");assert(f);
    for(int a=0;a<243;a++){
        Mask row[112]={};assert(fread(&filtermask[a],sizeof(Mask),1,f)==1);
        assert(fread(row,sizeof(Mask),107,f)==107);
        for(int i=0;i<14;i++)for(unsigned v=1;v<256;v++)
            tab[a][i][v]=tab[a][i][v&(v-1)]|row[8*i+__builtin_ctz(v)];
    }
    fclose(f);
    int limit=atoi(argv[2]);
    for(int arg=3;arg<argc;arg++){
        firstsp=atoi(argv[arg]); tr.assign(9*4096,Trans());
        vector<Node> q; unordered_set<Key,Hash> seen;
        for(int s=0;s<9;s++)for(int r=1;r<=3;r++){
            int rr=ed(r);
            if(!ok(rr,joinp(A(firstsp),A(s)))||!ok(rr,joinp(B(firstsp),B(s))))continue;
            int ab=mn(joinp(A(firstsp),B(firstsp)),joinp(A(s),B(s)));
            assert(ab/8+ab%8>=7);
            int op=3*s+r-1;
            q.push_back({{filtermask[27*firstsp+op],key(s,ab,rr)},-1,op,2});
        }
        int seeds=q.size(), mind=108, maxdepth=2;
        uint64_t closures=0,moves=0;
        size_t h=0;
        for(;h<q.size() && (int)seen.size()<limit;h++){
            Node n=q[h]; int s=n.k.m/4096;
            maxdepth=max(maxdepth,n.depth);
            Trans& z=transitions(n.k.m);
            if(n.depth>=3)for(int r=1;r<=3;r++)if(z.seam&(1<<(r-1))){
                closures++;
                Mask m=filtermask[27*firstsp+3*s+r-1];
                int pop=__builtin_popcountll(n.k.x.a&m.a)+__builtin_popcountll(n.k.x.b&m.b);
                mind=min(mind,pop);
                if(!pop){
                    vector<int> ops;
                    for(int i=(int)h;i>=0;i=q[i].parent)ops.push_back(q[i].op);
                    reverse(ops.begin(),ops.end());
                    printf("FAIL first=(%d,%d)",firstsp/3+1,firstsp%3+1);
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
        printf("first=%d,%d %s seeds=%d eligible_seen=%zu processed=%zu max_processed_rim=%d admissible_seams=%llu min_orbits=%d admissible_moves=%llu\n",
            firstsp/3+1,firstsp%3+1,h==q.size()?"EXHAUSTED":"LIMIT",seeds,seen.size(),h,maxdepth,
            (unsigned long long)closures,mind,(unsigned long long)moves);
    }
}
'''
exe = os.path.join(work, "bfs")
subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O3",
                "-x", "c++", "-", "-o", exe], input=src, text=True, check=True)
# The other three first-spoke types are apex exchanges of cases below.
p = subprocess.run([exe, os.path.join(work, "pal.bin"), "450000",
                    "0","1","2","4","5","8"], timeout=240, check=True)
```
