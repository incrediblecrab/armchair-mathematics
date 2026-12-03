```python
from pathlib import Path
import tempfile
import subprocess

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;

using U = uint32_t;
using Key = uint64_t;
int pc(U x) { return __builtin_popcount(x); }
int first(U x) { return __builtin_ctz(x); }

struct Seed {
    int r,b;
    U h;
    vector<int> canon;
};
struct Stats {
    long long rooted=0, rootedFree=0, free=0, hits=0, atBest=0;
    int best=-1;
};

int k,q,cap,lo,D;
U eb[7][7], pairEnds[21];
vector<unsigned char> fits;
vector<U> good, invMap;
vector<int> seedId;
vector<Seed> seeds;
Stats st[20];

void prepare() {
    q=k+2; D=k+1; cap=(k-1)*(k-2)/2; lo=(k==4 ? 13 : 16);
    const int L=q*(q-1)/2, M=1<<L;
    int t=0;
    for(int j=1;j<q;j++) for(int i=0;i<j;i++,t++) {
        eb[i][j]=eb[j][i]=1u<<t;
        pairEnds[t]=(1u<<i)|(1u<<j);
    }
    fits.assign(M,0); good.assign(M,0);
    seedId.assign(M,-1); invMap.assign(M,0);
    seeds.clear();
    int p[7]; iota(p,p+q,0);
    do {
        U top=0;
        for(int i=0;i<k;i++) for(int j=i+2;j<k;j++) top|=eb[p[i]][p[j]];
        for(U h=top;;h=(h-1)&top) {
            fits[h]=1;
            if(!h) break;
        }
    } while(next_permutation(p,p+q));
    for(int h=0;h<M;h++) if(fits[h])
        for(int e=0;e<L;e++) if(!(h&(1<<e))) good[h|(1<<e)]|=1u<<e;

    for(int z=1;z<M;z++) {
        U h=z;
        if(!good[h] || fits[h] || seedId[h]>=0 || pc(h)<lo-2*D) continue;
        U S=0;
        for(U a=h;a;a&=a-1) S|=pairEnds[first(a)];
        int r=pc(S);
        if(S!=(1u<<r)-1) continue;
        int id=seeds.size();
        vector<array<int,128>> autos;
        iota(p,p+r,0);
        do {
            U hp=0, inv=0;
            for(int j=1;j<r;j++) for(int i=0;i<j;i++)
                if(h&eb[i][j]) hp|=eb[p[i]][p[j]];
            for(int i=0;i<r;i++) inv|=U(i)<<(3*p[i]);
            assert(seedId[hp]<0 || seedId[hp]==id);
            seedId[hp]=id; invMap[hp]=inv;
            if(hp==h) {
                array<int,128> tr{};
                for(int m=1;m<(1<<r);m++) tr[m]=tr[m&(m-1)]|(1<<p[first(m)]);
                autos.push_back(tr);
            }
        } while(next_permutation(p,p+r));
        int mask=(1<<r)-1;
        Seed b{r,pc(h),h,vector<int>(1<<(2*r),-1)};
        for(int c=0;c<(1<<(2*r));c++) if(b.canon[c]<0)
            for(const auto &tr:autos)
                b.canon[tr[c&mask]|(tr[c>>r]<<r)]=c;
        seeds.push_back(move(b));
    }
    assert(seeds.size()==size_t(k==4 ? 9 : 43));
}

Key key(int id,int c,int i,int j,int l,int xy) {
    return (((((Key(id)*16384+c)*8+i)*8+j)*8+l)*2+xy);
}
struct Graph {
    U adj[24]{},inc[24]{},endset[32]{};
    int a[32]{},b[32]{},m=0;
    void add(int u,int v) {
        assert(u!=v && !(adj[u]&(1u<<v)) && m<31);
        adj[u]|=1u<<v; adj[v]|=1u<<u;
        inc[u]|=1u<<m; inc[v]|=1u<<m;
        endset[m]=(1u<<u)|(1u<<v); a[m]=u; b[m]=v; m++;
    }
};

bool witness(const Graph &g,int n,int removed,bool print) {
    for(int u=0;u<n;u++) for(int v=u+1;v<n;v++) {
        U omit=(1u<<u)|(1u<<v), S=0;
        for(int e=0;e<g.m;e++)
            if(e!=removed && !(g.endset[e]&omit)) S|=g.endset[e];
        if(pc(S)>k) continue;
        for(int i=0;pc(S)<k;i++) if(!(omit&(1u<<i))) S|=1u<<i;
        vector<int> p;
        for(U z=S;z;z&=z-1) p.push_back(first(z));
        do {
            bool ok=true;
            for(int j=1;j<k;j++)
                if((g.adj[p[j-1]]&(1u<<p[j])) &&
                   (removed<0 || g.endset[removed]!=((1u<<p[j-1])|(1u<<p[j]))))
                    ok=false;
            if(ok) {
                if(print) {
                    cout<<"add "<<g.a[removed]<<" "<<g.b[removed]<<"; omit "
                        <<u<<" "<<v<<"; path";
                    for(int i:p) cout<<" "<<i;
                    cout<<"; centers = remaining vertices\n";
                }
                return true;
            }
        } while(next_permutation(p.begin(),p.end()));
    }
    return false;
}

void test(const Graph &g,int r,int nSupport,Key root) {
    int m=g.m;
    auto &s=st[m]; s.rooted++;
    U all=(1u<<m)-1, successes=0;
    bool least=true, rootSeen=false;
    // A useful pair must cover at least lo-cap-1 edges. Outside the core
    // every vertex has degree at most two, including any padding isolates.
    assert(lo-cap-1>2+D);
    for(int u=0;u<r+2;u++) for(int v=u+1;v<r+2;v++) {
        U R=all&~(g.inc[u]|g.inc[v]);
        if(pc(R)>cap+1) continue;
        U S=0;
        for(U a=R;a;a&=a-1) S|=g.endset[first(a)];
        if(pc(S)>q) continue;
        U h=0, loc[20];
        for(U a=R;a;a&=a-1) {
            int e=first(a);
            int i=pc(S&((1u<<g.a[e])-1)), j=pc(S&((1u<<g.b[e])-1));
            loc[e]=eb[i][j]; h|=loc[e];
        }
        if(fits[h]) return;
        if(!good[h]) continue;
        for(U a=R;a;a&=a-1) if(loc[first(a)]&good[h]) successes|=a&-a;

        int id=seedId[h];
        assert(id>=0);
        if(least || (u==r && v==r+1)) {
            const auto &sd=seeds[id];
            int X=0,Y=0,iLocal=0;
            for(U a=S;a;a&=a-1,iLocal++) {
                U bit=a&-a;
                int ci=(invMap[h]>>(3*iLocal))&7;
                if(g.adj[u]&bit) X|=1<<ci;
                if(g.adj[v]&bit) Y|=1<<ci;
            }
            U A=g.adj[u]&~S&~(1u<<v), B=g.adj[v]&~S&~(1u<<u);
            int l=pc(A&B), i=pc(A)-l, j=pc(B)-l, xy=(g.adj[u]>>v)&1;
            Key f=min(key(id,sd.canon[X|(Y<<sd.r)],i,j,l,xy),
                      key(id,sd.canon[Y|(X<<sd.r)],j,i,l,xy));
            if(f<root) least=false;
            if(u==r && v==r+1) { assert(f==root); rootSeen=true; }
        }
    }
    assert(rootSeen && successes);
    s.rootedFree++;
    if(!least) return;
    s.free++;
    int w=pc(successes);
    if(w>s.best) { s.best=w; s.atBest=0; }
    if(w==s.best) s.atBest++;
    if(successes==all) {
        s.hits++;
        if(s.hits==1) {
            int n=max(k+6,nSupport);
            cout<<"HIT k="<<k<<" s="<<n-k-2<<" n="<<n<<" complement edges:";
            for(int e=0;e<m;e++) cout<<" ("<<g.a[e]<<","<<g.b[e]<<")";
            cout<<endl;
            assert(!witness(g,n,-1,false));
            for(int e=0;e<m;e++) assert(witness(g,n,e,true));
        }
    }
}

void generate() {
    for(int id=0;id<(int)seeds.size();id++) {
        const auto &sd=seeds[id];
        int r=sd.r, x=r, y=r+1, mask=(1<<r)-1;
        Graph base;
        for(int j=1;j<r;j++) for(int i=0;i<j;i++) if(sd.h&eb[i][j]) base.add(i,j);
        for(int c=0;c<(1<<(2*r));c++) {
            if(sd.canon[c]!=c) continue;
            int X=c&mask,Y=c>>r,rev=sd.canon[Y|(X<<r)];
            if(c>rev) continue;
            Graph stem=base;
            bool valid=true;
            for(int t=0;t<r;t++) {
                if((X>>t)&1) stem.add(t,x);
                if((Y>>t)&1) stem.add(t,y);
                if(pc(stem.adj[t])>D) valid=false;
            }
            if(!valid) continue;
            for(int xy=0;xy<=1;xy++) {
                int dx=D-pc(X)-xy, dy=D-pc(Y)-xy;
                for(int l=0;l<=min(dx,dy);l++)
                    for(int i=0;i<=dx-l;i++) for(int j=0;j<=dy-l;j++) {
                        int m=sd.b+pc(X)+pc(Y)+xy+2*l+i+j;
                        if(m<lo) continue;
                        Key root=key(id,c,i,j,l,xy);
                        if(root>key(id,rev,j,i,l,xy)) continue;
                        Graph g=stem;
                        if(xy) g.add(x,y);
                        int t=r+2;
                        for(int h=0;h<l;h++,t++) { g.add(t,x); g.add(t,y); }
                        for(int h=0;h<i;h++,t++) g.add(t,x);
                        for(int h=0;h<j;h++,t++) g.add(t,y);
                        assert(g.m==m && pc(g.adj[x]) && pc(g.adj[y]));
                        test(g,r,t,root);
                    }
            }
        }
    }
}
int main() {
    for(int v:{4,5}) {
        k=v; prepare();
        for(auto &s:st) s=Stats{};
        generate();
        cout<<"k m rooted rootedFree unrootedFree maxSuccessful numAtMax saturated\n";
        for(int m=lo;m<=cap+1+2*D;m++) {
            auto &s=st[m];
            cout<<k<<" "<<m<<" "<<s.rooted<<" "<<s.rootedFree<<" "<<s.free
                <<" "<<s.best<<" "<<s.atBest<<" "<<s.hits<<endl;
        }
    }
}
'''
with tempfile.TemporaryDirectory() as d:
    p = Path(d)
    (p / "search.cpp").write_text(src)
    subprocess.run(["c++", "-std=c++17", "-O3", "-march=native",
                    str(p / "search.cpp"), "-o", str(p / "search")], check=True)
    subprocess.run([str(p / "search")], check=True, timeout=275)
```
