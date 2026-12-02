```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;

using A = array<int,4>;
using Bits = uint32_t;
struct Seed { int x,p,m,y; };
const char *words[][4] = {
 {"adc","adbc","abdbc","dbadac"},
 {"adac","dacbd","dacbdc","dbcbadc"},
 {"badac","badaca","bcadaca","acabadac"},
 {"badac","badabc","bdabdbc","adabadac"},
 {"badac","bdacbd","bdacbdc","bdbcbadc"},
 {"cadac","cabdac","cabadac","abcadaca"},
 {"cbadc","cbacbd","cbacbdc","abacbadc"},
 {"abadac","abdacbd","abdacbdc","abdbcbadc"},
 {"cbadac","cbadabc","cbdabdbc","cadabadac"},
 {"cbadac","cbdacbd","cbdacbdc","bdbcbadac"},
 {"dcbadc","dcbadbc","dcabadbc","cbadbadac"},
 {"bcadaca","bacabdac","bacabadac","cabcbadaca"},
 {"cabadac","cabdacbd","cabdacbdc","cabdbcbadc"},
 {"dabadac","dabadabc","dabdabdbc","abadabadac"},
 {"dabadac","dabdacbd","dabdacbdc","dabdbcbadc"},
 {"acbadac","acbadaca","abcbadaca","cbacabadac"},
 {"acbadac","acbadabc","acbdabdbc","cadcabadac"},
 {"acbadac","acbdacbd","acbdacbdc","abdbcbadac"},
 {"bcbadac","bcbadabc","cbdcabdbc","bcadabadac"},
 {"bacbadc","bacbacbd","bacbacbdc","acabacbadc"},
 {"adcbadc","adcbadbc","adcabadbc","acbadbadac"},
 {"bdcbadc","bdcbadbc","bdcabadbc","bcbadbadac"}
};
vector<A> R;
vector<int> P,S,L;
vector<array<int,18>> D;
int elt(string w) {
    int v=0;
    for(char c:w) { v=R[v][c-'a']; assert(v>=0); }
    return v;
}
string word(int v) {
    string w;
    while(v) { w.push_back('a'+S[v]); v=P[v]; }
    reverse(w.begin(),w.end()); return w;
}
uint64_t key(A a) {
    uint64_t k=0;
    for(int j=0;j<4;j++) {
        assert(-32768<=a[j] && a[j]<=32767);
        k|=uint64_t(uint16_t(a[j]))<<(16*j);
    }
    return k;
}
struct Coset {
    int v;
    vector<int> low, inc;
    Bits need=0, exclude=0, below=0, cover=0, jump=0;
};
int main() {
    vector<A> V{{1,1,1,1}};
    V.reserve(1140000); R.reserve(1140000);
    R.push_back({-1,-1,-1,-1}); P.push_back(-1); S.push_back(-1); L.push_back(0);
    {
        unordered_map<uint64_t,int> ids;
        ids.reserve(1140000); ids[key(V[0])]=0;
        for(int v=0;v<(int)V.size() && L[v]<18;v++) {
            for(int s=0;s<4;s++) if(V[v][s]>0) {
                A a=V[v];
                for(int j=0;j<4;j++)
                    if(j!=s && (j<2 || s<2)) a[j]+=V[v][s];
                a[s]=-a[s];
                auto r=ids.emplace(key(a),(int)V.size());
                int u=r.first->second;
                if(r.second) {
                    V.push_back(a); R.push_back({-1,-1,-1,-1});
                    L.push_back(L[v]+1); P.push_back(v); S.push_back(s);
                }
                assert(L[u]==L[v]+1);
                R[v][s]=u; R[u][s]=v;
            }
        }
    }
    int n=V.size(); assert(n==1137339);
    D.resize(n);
    for(int v=1;v<n;v++) {
        int p=P[v],s=S[v];
        D[v][0]=p;
        for(int j=0;j<L[p];j++) {
            int u=R[D[p][j]][s];
            assert(u>=0 && L[u]<L[v]); D[v][j+1]=u;
        }
    }
    vector<Coset> Q;
    vector<int> cos(n,-1);
    auto members = [&](int v) {
        return A{v,R[v][2],R[v][3],R[R[v][2]][3]};
    };
    for(int v=0;v<n;v++) if(V[v][2]<0 && V[v][3]<0) {
        int i=Q.size(); Q.push_back(Coset{v});
        for(int u:members(v)) { assert(u>=0 && cos[u]<0); cos[u]=i; }
    }
    vector<A>().swap(V);
    vector<Seed> seeds;
    vector<int> xs;
    vector<Bits> source(Q.size());
    for(int h=0;h<22;h++) {
        auto w=words[h];
        int x=elt(w[0]), p=elt(w[1]), m=elt(w[2]), y=elt(w[3]);
        assert(cos[p]==cos[m] && Q[cos[m]].v==m && Q[cos[x]].v==x && Q[cos[y]].v==y);
        x=cos[x]; m=cos[m]; y=cos[y];
        if(!source[x]) { source[x]=Bits(1)<<xs.size(); xs.push_back(x); }
        Q[m].need|=Bits(1)<<h; Q[y].exclude|=Bits(1)<<h;
        seeds.push_back({x,p,m,y});
    }
    for(int i=0;i<(int)Q.size();i++) {
        auto &q=Q[i]; int z=q.v;
        q.below=source[i];
        for(int v:members(z)) for(int j=0;j<L[v];j++) {
            int u=D[v][j], k=cos[u]; assert(k>=0);
            if(L[u]+1==L[v] && k!=i) {
                assert(k<i); q.low.push_back(k);
            }
            if(Q[k].v!=u) continue;
            // Each entry contributes one upward edge at the actual maximal
            // endpoint u. Its other endpoint v need NOT be a maximum.
            q.inc.push_back(k);
            if(v==z) (L[u]+1==L[z] ? q.cover : q.jump)|=source[k];
        }
        sort(q.low.begin(),q.low.end());
        q.low.erase(unique(q.low.begin(),q.low.end()),q.low.end());
        for(int k:q.low) {
            q.need|=Q[k].need; q.exclude|=Q[k].exclude; q.below|=Q[k].below;
        }
    }
    vector<array<int,18>>().swap(D);
    vector<int> mark(Q.size(),-1),deg(Q.size()),I;
    long long trials=0,zx=0,pp=0,both=0,oldCov=0,seed0[4]={},distinct0[4]={};
    long long distinctAllZero=0,overlap=0,tops=0,tops0=0,elsewhere=0;
    long long primary[4]={},bylen[19][4]={};
    bool shown[4]={};
    for(int U=0;U<(int)Q.size();U++) {
        Bits active=Q[U].need & ~Q[U].exclude;
        if(!active) continue;
        tops++;
        int w=Q[U].v, k=L[w];
        // Projecting all full covers gives exactly the downward closure
        // of a maximum: every projected cover stays below that maximum,
        // and every full saturated chain projects to a path (allowing ties).
        I.clear(); I.push_back(U); mark[U]=U;
        for(size_t j=0;j<I.size();j++) {
            int v=I[j]; deg[v]=L[Q[v].v];
            for(int u:Q[v].low) if(mark[u]!=U) { mark[u]=U; I.push_back(u); }
        }
        for(int v:I) for(int u:Q[v].inc) {
            assert(mark[u]==U); ++deg[u];
        }
        Bits zeroP=0,posP=0;
        for(Bits b=active;b;b&=b-1) {
            int h=__builtin_ctz(b);
            auto t=seeds[h]; assert(mark[t.m]==U && mark[t.x]==U && mark[t.y]!=U);
            bool a=deg[t.x]==k, c=deg[t.m]>k;
            trials++; zx+=a; pp+=c; both+=a&&c;
            if(h==3) { primary[0]++;primary[1]+=a;primary[2]+=c;primary[3]+=a&&c; }
            if(a) (c ? posP : zeroP)|=source[t.x];
        }
        if(!(zeroP|posP)) continue;
        distinctAllZero+=__builtin_popcount(zeroP|posP);
        overlap+=__builtin_popcount(zeroP&posP);
        tops0+=zeroP!=0;
        Bits cover=0,jump=0,closure=0;
        int npos=0;
        for(int v:I) {
            assert(deg[v]>=k);
            if(deg[v]==k) continue;
            ++npos;
            cover|=Q[v].cover; jump|=Q[v].jump;
            // In source coordinates, this OR is the union of [e,v] over
            // the positive maxima, not a walk restricted to positive nodes.
            closure|=Q[v].below;
        }
        auto outcome=[&](Bits s) {
            return (s&cover)?0:(s&jump)?1:(s&closure)?3:2;
        };
        for(Bits b=active;b;b&=b-1) {
            auto t=seeds[__builtin_ctz(b)];
            if(deg[t.x]!=k) continue;
            if(deg[t.m]>k) oldCov+=outcome(source[t.x])==0;
            else ++seed0[outcome(source[t.x])];
        }
        for(Bits b=zeroP;b;b&=b-1) {
            int j=__builtin_ctz(b), x=xs[j]; Bits s=source[x];
            int a=outcome(s); ++distinct0[a]; ++bylen[k][a];
            if(a==2 && npos) ++elsewhere;
            if(!shown[a] && (a!=2 || npos)) {
                shown[a]=true;
                cout<<"example outcome="<<a<<" U="<<word(w)<<" x="<<word(Q[x].v)
                    <<" full ideal="<<4*I.size()<<" positive maxima="<<npos<<" d(x)="<<deg[x];
                for(Bits bb=active;bb;bb&=bb-1) {
                    int h=__builtin_ctz(bb); auto t=seeds[h];
                    if(t.x==x && deg[t.m]==k) {
                        cout<<" seed="<<h+1<<" p="<<word(t.p)<<" d(p)="<<deg[t.m]; break;
                    }
                }
                cout<<" eligible:";
                int z=-1;
                for(int v:I) {
                    if((Q[v].cover|Q[v].jump)&s) cout<<" "<<word(Q[v].v)<<":"<<deg[v];
                    if((Q[v].below&s) && deg[v]>k) z=v;
                }
                if(z>=0) cout<<" positive_z="<<word(Q[z].v)<<":"<<deg[z];
                cout<<endl;
            }
        }
    }
    cout<<"primary (trials,zx,pp,both):"; for(auto v:primary) cout<<" "<<v;
    cout<<"\nall seed-trials,zx,pp,both,old-positive-cover: "<<trials<<" "<<zx<<" "<<pp<<" "<<both<<" "<<oldCov;
    cout<<"\ntops considered, tops with zero-p targets, distinct all zero-source, distinct overlap of p categories: "
        <<tops<<" "<<tops0<<" "<<distinctAllZero<<" "<<overlap;
    cout<<"\nzero-p seed trials (positive cover, longer only, no positive above, hit):";
    for(auto v:seed0) cout<<" "<<v;
    cout<<"\nzero-p distinct triples (same order):"; for(auto v:distinct0) cout<<" "<<v;
    cout<<"\nno positive above but positive elsewhere: "<<elsewhere<<"\n";
    for(int k=0;k<=18;k++) if(bylen[k][0]+bylen[k][1]+bylen[k][2]+bylen[k][3]) {
        cout<<"length "<<k<<":"; for(auto v:bylen[k]) cout<<" "<<v; cout<<"\n";
    }
    assert(trials==374306 && zx==16768 && both==97 && oldCov==97);
}
'''
with TemporaryDirectory(dir=".") as t:
    path = Path(t).resolve()
    src = path/"check.cpp"
    src.write_text(cpp)
    exe = path/"check"
    subprocess.run(["c++","-std=c++17","-O3",str(src),"-o",str(exe)],check=True)
    subprocess.run([str(exe)],check=True)
```
