```python
import os, subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using B = __uint128_t;
using P = vector<int>;
const B ALL=(B(1)<<81)-1;
int A[81][81], N[81], form[40][81];
B lut[81][11][256];
int lsb(B b) {
    auto lo=uint64_t(b);
    return lo ? __builtin_ctzll(lo) : 64+__builtin_ctzll(uint64_t(b>>64));
}
B translate(B b,int x) {
    B r=0;
    for(int k=0;b;k++,b>>=8) r|=lut[x][k][int(b&255)];
    return r;
}
void init() {
    int nf=0;
    for(int x=0;x<81;x++) {
        int f=x; while(f && f%3==0) f/=3;
        for(int y=0;y<81;y++) {
            int u=x,v=y,z=0,dot=0;
            for(int j=1;j<=27;j*=3,u/=3,v/=3) {
                z+=j*((u%3+v%3)%3); dot+=(u%3)*(v%3);
            }
            A[x][y]=z;
            if(f%3==1) form[nf][y]=dot%3;
        }
        N[x]=A[x][x];
        if(f%3==1) nf++;
    }
    assert(nf==40);
    for(int x=0;x<81;x++) for(int k=0;k<11;k++) for(int b=1;b<256;b++) {
        int t=8*k+__builtin_ctz(b);
        lut[x][k][b]=lut[x][k][b&(b-1)]|(t<81 ? B(1)<<A[x][t] : 0);
    }
}
// Canonicalize over affine frames. The color rule discards frames equivariantly.
struct Canon {
    const P &p;
    int n,dimsize,rankof[81],order[81],color[12]; B best=~B(0);
    vector<P>* autos;
    Canon(const P &s, vector<P>* g=nullptr):p(s),n(s.size()),autos(g) {
        array<array<int,14>,12> h{};
        for(int f=0;f<40;f++) {
            int c[3]={};
            for(int x:p) c[form[f][x]]++;
            for(int i=0;i<n;i++) h[i][c[form[f][p[i]]]]++;
        }
        map<array<int,14>,int> counts;
        for(int i=0;i<n;i++) counts[h[i]]++;
        vector<pair<int,array<int,14>>> keys;
        for(auto kv:counts) keys.emplace_back(kv.second,kv.first);
        sort(keys.begin(),keys.end());
        for(int i=0;i<n;i++)
            color[i]=lower_bound(keys.begin(),keys.end(),make_pair(counts[h[i]],h[i]))-keys.begin();
        fill(rankof,rankof+81,-1);
        for(int i=0;i<n;i++) if(!color[i]) {
            order[0]=p[i]; rankof[p[i]]=0; rec(1); rankof[p[i]]=-1;
        }
    }
    void rec(int l) {
        int c=100;
        for(int i=0;i<n;i++) if(rankof[p[i]]<0) c=min(c,color[i]);
        if(c==100) {
            B h=0;
            for(int x:p) h|=B(1)<<rankof[x];
            if(h<=best) {
                if(autos && h<best) autos->clear();
                best=h;
                if(autos) {
                    P g;
                    for(int x:p) g.push_back(rankof[x]);
                    autos->push_back(g);
                }
            }
            dimsize=l;
            return;
        }
        for(int i=0;i<n;i++) if(color[i]==c && rankof[p[i]]<0) {
            int d=A[p[i]][N[order[0]]];
            for(int t=0;t<l;t++) {
                int a=A[order[t]][d],b=A[order[t]][N[d]];
                order[l+t]=a; order[2*l+t]=b;
                rankof[a]=l+t; rankof[b]=2*l+t;
            }
            rec(3*l);
            for(int t=l;t<3*l;t++) rankof[order[t]]=-1;
        }
    }
};
P unpack(B h) {
    P p;
    for(;h;h&=h-1) p.push_back(lsb(h));
    return p;
}
struct Search {
    B H[13], shift[13][81];
    int s[32]{},mass[32]{},M[5],y[5]{},n;
    Search(const array<B,13>& D,int W,int last) {
        n=W==12?4:5;
        fill(M,M+n,2); M[0]=last;
        for(int m=0;m<=12;m++) H[m]=ALL^(D[12-m]|(m<=3 ? D[3-m]:0));
    }
    int solve() {
        int seen=1;
        for(int j=0;j<n;j++) seen|=seen<<M[j];
        for(int m=1;m<=12;m++) if((seen>>m&1) && !H[m]) return 0;
        for(int m=1;m<=12;m++) if(seen>>m&1)
            for(int x=0;x<81;x++) shift[m][x]=translate(H[m],N[x]);
        return dfs(0)?2:1;
    }
    bool dfs(int j) {
        int sz=1<<j;
        B options=ALL;
        if(j && M[j]==M[j-1]) options&=ALL<<y[j-1];
        for(int t=0;t<sz && options;t++)
            options&=shift[mass[t]+M[j]][s[t]];
        while(options) {
            int v=lsb(options); options&=options-1; y[j]=v;
            if(j+1==n) return true;
            for(int t=0;t<sz;t++) {
                s[t+sz]=A[s[t]][v]; mass[t+sz]=mass[t]+M[j];
            }
            if(dfs(j+1)) return true;
        }
        return false;
    }
    void verify(const array<B,13>& D) {
        for(int b=1;b<(1<<n);b++) {
            int m=0,u=0;
            for(int j=0;j<n;j++) if(b>>j&1) m+=M[j],u=A[u][y[j]];
            assert(!(D[12-m]>>u&1) && (m>3 || !(D[3-m]>>u&1)));
        }
    }
};
long long stats[2][3][2][5]{}; // all, misses, full rejection, DFS rejection, survivors
bool printed[3][2]{};
void test(const P &p,int mask,int W,int orbit) {
    array<B,13> D{}; D[0]=1;
    int used=0;
    for(int i=0;i<(int)p.size();i++) for(int k=0;k<=((mask>>i)&1);k++) {
        used++;
        for(int j=used;j>0;j--) D[j]|=translate(D[j-1],p[i]);
    }
    assert(!(D[3]&1));
    for(int last:{2,3}) {
        auto inc=[&](int field) {
            stats[0][W-10][last-2][field]++;
            stats[1][W-10][last-2][field]+=orbit;
        };
        inc(0); if(D[12]&1) continue; inc(1);
        Search q(D,W,last); int v=q.solve(); inc(2+v);
        if(v==2) {
            q.verify(D);
            if(!printed[W-10][last-2]) {
                cout<<"witness W="<<W<<" tokens";
                for(int i=0;i<(int)p.size();i++) for(int k=0;k<=((mask>>i)&1);k++) cout<<" "<<p[i];
                cout<<" (mass,y)";
                for(int j=0;j<q.n;j++) cout<<" ("<<q.M[j]<<","<<q.y[j]<<")";
                cout<<endl; printed[W-10][last-2]=true;
            }
        }
    }
}
int main() {
    init(); set<B> level{1};
    for(int n=1;n<=12;n++) {
        set<B> next;
        for(B h:level) {
            P p=unpack(h);
            vector<P> g;
            Canon c(p,n>=5?&g:nullptr); assert(c.best==h);
            if(n>=5) {
                for(auto &a:g) for(int &x:a) {
                    auto it=lower_bound(p.begin(),p.end(),x); assert(it!=p.end() && *it==x);
                    x=it-p.begin();
                }
                vector<bool> seen(1<<n);
                for(int mask=0;mask<(1<<n);mask++) {
                    int W=n+__builtin_popcount((unsigned)mask);
                    if(W<10 || W>12 || seen[mask]) continue;
                    int orbit=0;
                    for(const P &a:g) {
                        int b=0;
                        for(int i=0;i<n;i++) if(mask>>i&1) b|=1<<a[i];
                        if(!seen[b]) {seen[b]=true;orbit++;}
                    }
                    assert(seen[mask] && orbit);
                    test(p,mask,W,orbit);
                }
            }
            if(n==12) continue;
            B forbidden=h;
            for(int x:p) for(int y:p) forbidden|=B(1)<<N[A[x][y]];
            for(int a=0;a<min(81,c.dimsize+1);a++) if(!(forbidden>>a&1)) {
                p.push_back(a); next.insert(Canon(p).best); p.pop_back();
            }
        }
        cout<<"cap size "<<n<<" orbits "<<level.size()<<endl;
        level.swap(next);
    }
    for(int W:{10,11,12}) for(int last:{2,3}) for(int mode:{0,1}) {
        cout<<"W "<<W<<" last "<<last<<(mode?" labeled":" orbit")<<" counts";
        auto &z=stats[mode][W-10][last-2];
        assert(z[1]==z[2]+z[3]+z[4]);
        for(auto v:z) cout<<" "<<v;
        cout<<endl;
    }
}
'''
with tempfile.TemporaryDirectory() as d:
    p = Path(d)
    (p / "c.cpp").write_text(src)
    subprocess.run(["g++", "-O3", "-std=c++17", str(p/"c.cpp"), "-o", str(p/"c")], check=True)
    subprocess.run([str(p/"c")], check=True, timeout=282)
```
