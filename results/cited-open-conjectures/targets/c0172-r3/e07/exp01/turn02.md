```python
from pathlib import Path
from tempfile import mkdtemp
import subprocess

work = Path(mkdtemp(prefix="triangular-core-"))
print("Work directory:", work, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;

using Rows=array<uint16_t,15>;
using Colors=array<int,15>;
using Face=array<int,3>;
int pc(int x){return __builtin_popcount(unsigned(x));}
int lo(int x){return __builtin_ctz(unsigned(x));}
int bit(int x){return 1<<x;}
struct Tri {
    int n,d[15]{},other[15][15]{},inc[15]{},all;
    Rows g;
    vector<Face> fs;
    Tri(int n,Rows g):n(n),g(g) {
        for(int i=0;i<n;++i){
            d[i]=pc(g[i]); assert(d[i]>=3);
            for(int j=0;j<n;++j) if(g[i]&bit(j)){
                assert(g[j]&bit(i));
                int b=g[i]&g[j]; assert(pc(b)==2);
                other[i][j]=lo(b)^lo(b&(b-1));
                if(i<j) for(int k=j+1;k<n;++k) if(b&bit(k)){
                    for(int v:{i,j,k}) inc[v]|=bit(fs.size());
                    fs.push_back({i,j,k});
                }
            }
        }
        assert(int(fs.size())==2*n-4);
        all=bit(fs.size())-1;
    }
    template<class F> void flags(F f) const {
        for(int t=0;t<int(fs.size());++t) for(int j=0;j<3;++j) for(int k:{1,2})
            f(t,fs[t][j],fs[t][(j+k)%3],fs[t][(j+3-k)%3]);
    }
    // A flag determines a canonical breadth-first numbering: traverse each
    // vertex link from its inherited ordered pair of consecutive neighbors.
    Rows key(int a,int b,int c) const {
        int id[15],ord[15],first[15],second[15],cnt=1;
        fill_n(id,n,-1); id[a]=0; ord[0]=a; first[a]=b; second[a]=c;
        Rows out{};
        for(int i=0;i<cnt;++i){
            int v=ord[i], x=first[v],y=second[v], adj=0;
            do {
                if(id[x]<0){
                    id[x]=cnt; ord[cnt++]=x; first[x]=v; second[x]=y;
                }
                adj|=bit(id[x]);
                int z=other[v][y]^x; x=y; y=z;
            } while(x!=first[v]);
            out[i]=adj;
        }
        assert(cnt==n);
        return out;
    }
    Rows canon() const {
        auto rank=[&](int a,int b,int c){
            return (((d[a]*16+d[b])*16+d[c])*16+d[other[a][b]^c]);
        };
        int high=-1;
        flags([&](int,int a,int b,int c){high=max(high,rank(a,b,c));});
        Rows best; best.fill(65535);
        flags([&](int,int a,int b,int c){
            if(rank(a,b,c)==high) best=min(best,key(a,b,c));
        });
        return best;
    }
    vector<int> roots(long long &ordered) const {
        set<Rows> codes,facecodes;
        vector<Rows> mins(fs.size()); for(auto &r:mins)r.fill(65535);
        flags([&](int t,int a,int b,int c){
            auto r=key(a,b,c); codes.insert(r); mins[t]=min(mins[t],r);
        });
        ordered+=codes.size();
        vector<int> reps;
        for(int t=0;t<int(fs.size());++t)
            if(facecodes.insert(mins[t]).second)reps.push_back(t);
        return reps;
    }
    void expand(set<Rows>& dst) const {
        for(int v=0;v<n;++v){
            int ring[15],k=0,start=lo(g[v]),x=start,y=lo(g[v]&g[start]);
            do {
                ring[k++]=x; int z=other[v][y]^x; x=y; y=z;
            } while(x!=start);
            for(int i=0;i<k;++i)for(int j=i+2;j<k && j-i<=k-2;++j){
                Rows h=g; h[n]=bit(v); h[v]|=bit(n);
                for(int s=i;s<=j;++s){
                    int w=ring[s]; h[w]|=bit(n); h[n]|=bit(w);
                    if(s!=i && s!=j){ h[w]&=~bit(v); h[v]&=~bit(w); }
                }
                dst.insert(Tri(n+1,h).canon());
            }
        }
    }
};

struct Search {
    const Tri& t;
    int neq[15]{}, cls[4]{}, need, best=16;
    bool optimize;
    Colors out{};
    Search(const Tri& t,int rainbow,int need,bool optimize=false):
        t(t),need(need),optimize(optimize){
        for(int b=rainbow;b;b&=b-1){
            auto f=t.fs[lo(b)];
            for(int v:f)for(int w:f)if(v!=w)neq[v]|=bit(w);
        }
    }
    int seen(int neighbors) const {
        return !!(neighbors&cls[0])+!!(neighbors&cls[1])
              +!!(neighbors&cls[2])+!!(neighbors&cls[3]);
    }
    bool dfs(int left){
        for(int b=need;b;b&=b-1){
            int a=t.g[lo(b)];
            if(seen(a)+pc(a&left)<3)return false;
        }
        if(!left){
            int bad=0;
            for(int v=0;v<t.n;++v)bad+=(seen(t.g[v])<3);
            if(bad<best){
                best=bad;
                for(int c=0;c<4;++c)
                    for(int b=cls[c];b;b&=b-1)out[lo(b)]=c;
            }
            return !optimize || !best;
        }
        int v=-1,domain=0,score=-1000;
        for(int b=left;b;b&=b-1){
            int w=lo(b),a=neq[w],dom=0;
            for(int c=0;c<4;++c)if(!(a&cls[c]))dom|=bit(c);
            if(!dom)return false;
            int s=pc(a&left)-16*pc(dom);
            if(s>score){v=w; domain=dom; score=s;}
        }
        for(int b=domain;b;b&=b-1){
            int c=lo(b); cls[c]|=bit(v);
            bool stop=dfs(left^bit(v));
            cls[c]^=bit(v);
            if(stop)return true;
        }
        return false;
    }
    bool run(int outer){
        int left=bit(t.n)-1;
        for(int c=0;c<3;++c){
            int v=t.fs[outer][c]; cls[c]=bit(v); left^=bit(v);
        }
        dfs(left); return best!=16;
    }
};

// Verify the actual missing-color extension on B. Return base deficiencies
// BEFORE insertion for the downward-cone coverage proof.
int verify(const Tri& t,int outer,int B,const Colors& c){
    int seen[15]{},D=0;
    for(int v=0;v<t.n;++v){
        for(int b=t.g[v];b;b&=b-1)seen[v]|=bit(c[lo(b)]);
        if(pc(seen[v])<3)D|=bit(v);
    }
    auto colors=[&](Face f){return bit(c[f[0]])|bit(c[f[1]])|bit(c[f[2]]);};
    assert(!(B&bit(outer)) && pc(colors(t.fs[outer]))==3);
    for(int b=B;b;b&=b-1){
        Face f=t.fs[lo(b)]; int m=colors(f); assert(pc(m)==3);
        for(int v:f)seen[v]|=15^m;
    }
    for(int v=0;v<t.n;++v)assert(pc(seen[v])>=3);
    return D;
}
struct Cover {
    const Tri& t;
    int outer;
    const Colors& proper;
    unordered_set<int> done;
    bool solve(int B){
        if(!done.insert(B).second)return true;
        Colors c;
        if((B|bit(outer))==t.all)c=proper;
        else {
            int need=0;
            for(int v=0;v<t.n;++v)if(!(t.inc[v]&B))need|=bit(v);
            Search strict(t,B|bit(outer),bit(t.n)-1);
            if(strict.run(outer))c=strict.out;
            else{
                Search exact(t,B|bit(outer),need);
                if(!exact.run(outer)){
                    cout<<"PINNED FAILURE n="<<t.n<<" rows";
                    for(int v=0;v<t.n;++v)cout<<" "<<t.g[v];
                    cout<<" outer_index="<<outer<<" face_mask="<<B<<endl;
                    return false;
                }
                c=exact.out;
            }
        }
        int D=verify(t,outer,B,c);
        for(int b=D;b;b&=b-1){
            int child=B&~t.inc[lo(b)]; assert(child!=B);
            if(!solve(child))return false;
        }
        return true;
    }
};

int main(){
    const int expected[]={1,0,1,3,12,52,241,1173,5929,30880,164796,897380};
    set<Rows> layer;
    for(int n=4;n<=15;++n){
        if(n==4 || n==6){
            Rows seed{};
            for(int v=0;v<n;++v)for(int w=0;w<n;++w)
                if(v!=w && (n==4 || (v^1)!=w))seed[v]|=bit(w);
            layer.insert(Tri(n,seed).canon());
        }
        set<Rows> next;
        ofstream data("cores"+to_string(n)+".txt");
        long long ordered=0,marked=0;
        for(auto g:layer){
            Tri t(n,g); auto reps=t.roots(ordered); marked+=reps.size();
            for(int v=0;v<n;++v)data<<g[v]<<" ";
            data<<reps.size(); for(int f:reps)data<<" "<<f;
            data<<"\n";
            if(n<15)t.expand(next);
        }
        assert(ordered==expected[n-4]);
        cout<<"generated "<<n<<" spheres="<<layer.size()<<" marked="<<marked
            <<" ordered="<<ordered<<endl;
        layer.swap(next);
    }
    for(int n=4;n<=15;++n){
        ifstream data("cores"+to_string(n)+".txt");
        long long cores=0,goodcores=0,marked=0,goodmarked=0,nodes=0;
        Rows g{};
        while(data>>g[0]){
            for(int v=1;v<n;++v)data>>g[v];
            int k; data>>k; vector<int> reps(k); for(auto &f:reps)data>>f;
            Tri t(n,g); ++cores; marked+=k;
            Search p(t,t.all,0,true); assert(p.run(0));
            if(!p.best){
                ++goodcores;goodmarked+=k;
                for(int f:reps)assert(!verify(t,f,t.all^bit(f),p.out));
                nodes+=k;
            }else{
                for(int f:reps){
                    Cover C{t,f,p.out,{}};
                    if(!C.solve(t.all^bit(f)))return 2;
                    nodes+=C.done.size();
                }
            }
        }
        cout<<"passed "<<n<<" cores="<<cores<<" marked="<<marked
            <<" masks="<<(marked*(1LL<<(2*n-5)))<<" cover_nodes="<<nodes
            <<" universal_cores="<<goodcores<<" universal_marked="<<goodmarked<<endl;
    }
}
'''
(work/"test.cpp").write_text(src)
subprocess.run(["g++", "-std=c++17", "-O3", "-march=native", "test.cpp", "-o", "test"],
               cwd=work, check=True)
p = subprocess.run([str(work/"test")], cwd=work)
print("Return code:", p.returncode)
```
