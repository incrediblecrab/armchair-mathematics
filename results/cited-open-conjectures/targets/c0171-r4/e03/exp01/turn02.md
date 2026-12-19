```python
from pathlib import Path
import subprocess, time

work = Path("/tmp/randic-b4-b4u427c_")
assert (work / "trees.txt").is_file()
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using namespace std;
using U = uint64_t;
static U bit(int i){return U(1)<<i;}
static int ix(U x){return __builtin_ctzll(x);}
static int pc(U x){return __builtin_popcountll(x);}
static U take(U &s){U x=s&-s;s-=x;return x;}
static U mix64(U x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
struct G{
    int n=0;
    U a[64]{};
    U all()const{return n==64?~U(0):bit(n)-1;}
    void edge(int i,int j){a[i]|=bit(j);a[j]|=bit(i);}
    void del(int i,int j){a[i]&=~bit(j);a[j]&=~bit(i);}
    int newv(){if(n==64)throw runtime_error("64-vertex limit reached");return n++;}
};
static G parse(const string &s){
    G g;istringstream f(s);if(!(f>>g.n)||g.n<2||g.n>64)throw runtime_error("bad order");
    int i,j;while(f>>i){if(!(f>>j)||i<0||j<=i||j>=g.n||(g.a[i]&bit(j)))throw runtime_error("bad edge");g.edge(i,j);}return g;
}
static void emit(ostream &o,const G &g){
    o<<g.n;for(int i=0;i<g.n;i++){U s=g.a[i]&~(bit(i)-1);while(s)o<<' '<<i<<' '<<ix(take(s));}o<<'\n';
}
struct Chain{int u,w,v,len;U inner;};
static vector<Chain> chains(const G &g){
    U used[64]{};vector<Chain> c;
    for(int u=0;u<g.n;u++)if(pc(g.a[u])!=2){
        for(U s=g.a[u];s;){
            int w=ix(take(s));if(used[u]&bit(w))continue;
            int p=u,v=w,l=1;U inner=0;
            while(pc(g.a[v])==2){inner|=bit(v);int z=ix(g.a[v]&~bit(p));p=v;v=z;l++;}
            used[u]|=bit(w);used[v]|=bit(p);
            c.push_back({u,w,v,l,inner});
        }
    }return c;
}
static bool reduced_noncycle(const G &g){
    U two=0;for(int i=0;i<g.n;i++)if(pc(g.a[i])==2)two|=bit(i);
    if(two==g.all())return false;
    for(U it=g.all()^two;it;){
        int u=ix(take(it));
        for(U s=g.a[u]&two;s;){
            int v=ix(take(s)),p=u,l=1;
            while(two&bit(v)){if(l==4)return false;int z=ix(g.a[v]&~bit(p));p=v;v=z;l++;}
            if(l==4&&v!=u)return false;
        }
    }return true;
}
static U expand(G &g,const Chain &c,int add){
    U inner=c.inner;g.del(c.u,c.w);int p=c.u;
    for(int j=0;j<add;j++){int z=g.newv();inner|=bit(z);g.edge(p,z);p=z;}
    g.edge(p,c.w);return inner;
}
struct Record{vector<U> data;};
static bool match(const G &g,const U *a,U rem,const U *cand){
    if(!rem)return true;
    int x=-1,best=65;
    for(U s=rem;s;){int v=ix(take(s)),p=pc(cand[v]);if(p<best){best=p;x=v;if(p<=1)break;}}
    if(!best)return false;
    rem^=bit(x);
    for(U s=cand[x];s;){
        U bw=take(s);int w=ix(bw);U next[64];bool ok=true;
        for(U z=rem;z;){
            U by=take(z);int y=ix(by);
            U t=cand[y]&~bw&((g.a[x]&by)?a[w]:~a[w]);
            if(!t){ok=false;break;}next[y]=t;
        }
        if(ok&&match(g,a,rem,next))return true;
    }return false;
}
struct Unique{
    unordered_multimap<U,Record> db;
    bool insert(const G &g){
        U h[64],v[64];
        for(int i=0;i<g.n;i++)h[i]=mix64(pc(g.a[i])+17);
        for(int round=0;round<4;round++){
            for(int i=0;i<g.n;i++){
                U x=0;for(U s=g.a[i];s;)x+=h[ix(take(s))];
                v[i]=mix64(h[i]+0x9e3779b97f4a7c15ULL*x);
            }memcpy(h,v,sizeof(U)*g.n);
        }
        U key=mix64(g.n);for(int i=0;i<g.n;i++)key+=h[i];
        auto range=db.equal_range(key);
        for(auto it=range.first;it!=range.second;++it){
            auto &q=it->second.data;if(q.size()!=size_t(2*g.n))continue;
            U cand[64];bool ok=true;
            for(int i=0;i<g.n;i++){
                U s=0;for(int j=0;j<g.n;j++)if(h[i]==q[g.n+j])s|=bit(j);
                if(!s){ok=false;break;}cand[i]=s;
            }
            if(ok&&match(g,q.data(),g.all(),cand))return false;
        }
        Record r;r.data.reserve(2*g.n);r.data.insert(r.data.end(),g.a,g.a+g.n);
        r.data.insert(r.data.end(),h,h+g.n);db.emplace(key,move(r));return true;
    }
};
static U hood(const G &g,U s){U x=0;while(s)x|=g.a[ix(take(s))];return x;}
static int radius(const G &g){
    int r=g.n;
    for(int i=0;i<g.n;i++){
        U seen=bit(i),fr=seen;int e=0;
        while(seen!=g.all()&&e<r){fr=hood(g,fr)&~seen;if(!fr)throw runtime_error("disconnected");seen|=fr;e++;}
        r=min(r,e);
    }return r;
}
// far[i][j] = vertices at distance >= j in the expanded predecessor.
// A chord changes distances only along the two routes through that chord.
struct Dist{
    U far[64][34];unsigned char d[64][64],ord[64];int t;
    bool init(const G &g){
        t=max(1,(g.n-3)/2);
        int start=0;for(int i=1;i<g.n;i++)if(pc(g.a[i])>pc(g.a[start]))start=i;
        for(int k=0;k<g.n;k++){
            int i=k==0?start:k==start?0:k;ord[k]=i;
            U fr=bit(i),seen=0;
            memset(d[i],t,g.n);
            for(int j=0;j<t;j++){
                far[i][j]=g.all()^seen;
                if(!fr)return false;
                for(U s=fr;s;)d[i][ix(take(s))]=j;
                seen|=fr;if(j+1<t)fr=hood(g,fr)&~seen;
            }
            far[i][t]=g.all()^seen;if(!far[i][t])return false;
        }
        sort(ord,ord+g.n,[&](int i,int j){return pc(far[i][t])<pc(far[j][t]);});
        return true;
    }
    bool chord(int n,int u,int v)const{
        for(int k=0;k<n;k++){
            int i=ord[k];
            if(!(far[i][t]&far[v][max(0,t-1-d[i][u])]&far[u][max(0,t-1-d[i][v])]))return false;
        }return true;
    }
};
struct Search{
    Unique uniq;ostream &out;long long hist[5]{},calls=0,expanded=0,passed=0;int maxn=0;
    Search(ostream &o):out(o){}
    void save(const G &g){
        if(!uniq.insert(g))return;
        int b=g.n-2*radius(g);if(b<0||b>4)throw runtime_error("radius filter mismatch");
        hist[b]++;maxn=max(maxn,g.n);emit(out,g);
    }
    bool probe(G &g,U a,U b,bool both=false){
        expanded++;Dist d;if(!d.init(g))return false;
        U eligible=0;for(int i=0;i<g.n;i++)if(pc(g.a[i])<6)eligible|=bit(i);
        // With two expanded chains both must be split. For one long
        // expanded chain (>6 edges) both chord ends must split it.
        for(U s=a&eligible;s;){
            U bu=take(s);int u=ix(bu);U vs=b&eligible&~(bu|g.a[u]);
            if(both)vs&=~(bu-1);
            else if(a&bu)vs&=~((bu-1)&a&b); // avoid reversed copies when both orientations are allowed
            while(vs){
                int v=ix(take(vs));calls++;if(!d.chord(g.n,u,v))continue;
                g.edge(u,v);
                if(reduced_noncycle(g)){passed++;save(g);}
                g.del(u,v);
            }
        }return true;
    }
    void successors(G &g){
        probe(g,g.all(),g.all(),true);
        auto c=chains(g);
        for(int i=0;i<int(c.size());i++)if(c[i].len>=2){
            for(int l=c[i].len+2;l<=9;l+=2){
                G h=g;U a=expand(h,c[i],l-c[i].len);
                if(!probe(h,a,l>6?a:h.all(),l>6))break;
                if(l>6)continue;
                for(int j=i+1;j<int(c.size());j++)if(c[j].len>=2){
                    for(int t=c[j].len+2;t<=6;t+=2){
                        G z=h;U b=expand(z,c[j],t-c[j].len);
                        if(!probe(z,a,b))break;
                    }
                }
            }
        }
    }
};
int main(int argc,char **argv){
    if(argc!=6)return 2;
    string mode=argv[1];ifstream in(argv[2]);ofstream out(argv[3]);if(!in||!out)return 3;
    int lo=stoi(argv[4]),hi=stoi(argv[5]);Search q(out);string s;int idx=0,parents=0;
    auto st=chrono::steady_clock::now();
    if(mode=="rank2"&&lo==0){
        // A pure-cycle predecessor plus one chord has two unsubdivided
        // arcs of lengths 2 or 3 in the reduced child, hence order 4..6.
        for(int n=4;n<=6;n++){G g;g.n=n;for(int i=0;i<n;i++)g.edge(i,(i+1)%n);q.probe(g,g.all(),g.all(),true);}
    }
    while(idx<hi&&getline(in,s)){
        if(idx++<lo)continue;
        G g=parse(s);parents++;
        if(mode=="merge")q.save(g);else q.successors(g);
    }
    out.close();if(!out)return 4;
    cout<<"parents="<<parents<<" unique="<<q.uniq.db.size()<<" b-counts=";
    for(auto x:q.hist)cout<<x<<',';
    cout<<" max_n="<<q.maxn<<" expanded="<<q.expanded<<" chords="<<q.calls<<" accepted_with_repetitions="<<q.passed
        <<" sec="<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;
}
'''
(work / "search.cpp").write_text(src)
exe = str(work / "search")
subprocess.run(["g++", "-std=c++17", "-O3", "-march=native", str(work/"search.cpp"), "-o", exe], check=True)
for k in (1, 2):
    inp = work/("trees.txt" if k == 1 else f"rank{k-1}.txt")
    out = work/f"rank{k}.txt"
    p = subprocess.run([exe, "rank2" if k == 2 else "gen", str(inp), str(out), "0", "2000000000"],
                       capture_output=True, text=True, timeout=115)
    print("rank", k, p.stdout, p.stderr, flush=True)
    p.check_returncode()
```
