```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# Cross-check the exhaustion without the predecessor edge-score pruning.
# Score every b=4 graph, so the final conclusion need not use the leaf bounds.
def seeds():
    for D in range(1, 16):
        def key(a):
            def rooted(i, p):
                return tuple(sorted(rooted(j, i) for j in a[i] if j != p))
            m = D//2
            return rooted(m, -1) if D%2 == 0 else tuple(sorted((rooted(m,m+1), rooted(m+1,m))))
        path = tuple(tuple(w for w in (i-1,i+1) if 0 <= w <= D) for i in range(D+1))
        layer = [(path, tuple(range(D+1)), tuple(range(D,-1,-1)))]
        for extra in range(5):
            n = D+1+extra
            b = n-2*((D+1)//2)
            if b > 4:
                break
            nxt = {}
            for a,da,db in layer:
                good = True
                for u,ns in enumerate(a):
                    if len(ns) == 2:
                        continue
                    for v in ns:
                        p,l = u,1
                        while len(a[v]) == 2:
                            p,v = v,next(w for w in a[v] if w != p)
                            l += 1
                        good &= l <= 3
                if good:
                    yield ' '.join(map(str,[n]+[z for i,ns in enumerate(a) for j in ns if i<j for z in (i,j)]))
                if b < 4:
                    for v in range(n):
                        if max(da[v],db[v]) < D:
                            h = list(a)
                            h[v] += (n,)
                            h = tuple(h+[(v,)])
                            nxt.setdefault(key(h),(h,da+(da[v]+1,),db+(db[v]+1,)))
            layer = nxt.values()

code = r'''
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
using I=int64_t;
U bit(int i){return U(1)<<i;}
int pc(U s){return __builtin_popcountll(s);}
int pop(U& s){int i=__builtin_ctzll(s);s&=s-1;return i;}
struct G{
    int n=0;U a[64]{};
    U all()const{return n==64?~U(0):bit(n)-1;}
    void edge(int u,int v){a[u]|=bit(v);a[v]|=bit(u);}
    void del(int u,int v){a[u]&=~bit(v);a[v]&=~bit(u);}
    int nv(){if(n==64)throw runtime_error("order limit");return n++;}
    U hood(U s)const{U t=0;while(s)t|=a[pop(s)];return t;}
    int radius()const{
        int r=n;
        for(int i=0;i<n;i++){U f=bit(i),s=f;int j=0;
            while(s!=all()&&j<r){f=hood(f)&~s;if(!f)throw runtime_error("disconnected");s|=f;++j;}
            r=min(r,j);
        }return r;
    }
    void show()const{
        cout<<"edges:";for(int u=0;u<n;u++)for(U s=a[u]&~(bit(u)-1);s;)cout<<" "<<u<<"-"<<pop(s);cout<<endl;
    }
};
U mix(U x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
using DB=unordered_multimap<U,vector<U>>;
bool iso(const G &g,const U *adj,U rem,const U *cand){
    if(!rem)return true;int x=-1,best=65;
    for(U s=rem;s;){int i=pop(s),t=pc(cand[i]);if(t<best){best=t;x=i;if(t<2)break;}}
    rem^=bit(x);
    for(U s=cand[x];s;){
        int w=pop(s);U c[64];bool ok=true;
        for(U z=rem;z;){int i=pop(z);c[i]=cand[i]&~bit(w)&((g.a[x]&bit(i))?adj[w]:~adj[w]);if(!c[i]){ok=false;break;}}
        if(ok&&iso(g,adj,rem,c))return true;
    }return false;
}
bool fresh(DB& db,const G& g){
    U h[64],w[64];for(int i=0;i<g.n;i++)h[i]=mix(1+pc(g.a[i]));
    for(int j=0;j<3;j++){
        for(int i=0;i<g.n;i++){U z=0;for(U s=g.a[i];s;)z+=h[pop(s)];w[i]=mix(h[i]+0x9e3779b97f4a7c15ULL*z);}
        memcpy(h,w,8*g.n);
    }
    U key=mix(g.n);for(int i=0;i<g.n;i++)key+=h[i];auto rr=db.equal_range(key);
    for(auto it=rr.first;it!=rr.second;++it){
        auto &q=it->second;if(q.size()!=2u*g.n)continue;
        U c[64]{};bool ok=true;
        for(int i=0;i<g.n;i++){
            for(int j=0;j<g.n;j++)if(h[i]==q[g.n+j])c[i]|=bit(j);
            if(!c[i]){ok=false;break;}
        }
        if(ok&&iso(g,q.data(),g.all(),c))return false;
    }
    vector<U> q(g.a,g.a+g.n);q.insert(q.end(),h,h+g.n);db.emplace(key,move(q));return true;
}
struct C{int u,w,v,len;U inner;};
vector<C> chains(const G& g){
    vector<C> c;U used[64]{};
    for(int u=0;u<g.n;u++)if(pc(g.a[u])!=2)for(U s=g.a[u];s;){
        int w=pop(s);if(used[u]&bit(w))continue;int p=u,v=w,l=1;U a=0;
        while(pc(g.a[v])==2){a|=bit(v);int z=__builtin_ctzll(g.a[v]&~bit(p));p=v;v=z;l++;}
        used[u]|=bit(w);used[v]|=bit(p);c.push_back({u,w,v,l,a});
    }return c;
}
bool reduced(const G& g){
    U two=0;for(int i=0;i<g.n;i++)if(pc(g.a[i])==2)two|=bit(i);
    if(two==g.all())return false;
    for(U it=g.all()^two;it;){
        int u=pop(it);for(U s=g.a[u]&two;s;){
            int p=u,v=pop(s),l=1;
            while(two&bit(v)){if(l==4)return false;int z=__builtin_ctzll(g.a[v]&~bit(p));p=v;v=z;l++;}
            if(l==4&&u!=v)return false;
        }
    }return true;
}
U expand(G& g,C c,int l){
    int p=c.u;U a=c.inner;g.del(p,c.w);
    while(l-->c.len){int z=g.nv();g.edge(p,z);p=z;a|=bit(z);}g.edge(p,c.w);return a;
}
struct Dists{
    U far[64][34];unsigned char d[64][64],ord[64];int t;
    bool init(const G& g){
        t=max(1,(g.n-3)/2);int hub=0;
        for(int i=1;i<g.n;i++)if(pc(g.a[i])>pc(g.a[hub]))hub=i;
        for(int k=0;k<g.n;k++){
            int i=k==0?hub:k==hub?0:k;ord[k]=i;
            U f=bit(i),seen=0;memset(d[i],t,g.n);
            for(int j=0;j<t;j++){
                if(!f)return false;far[i][j]=g.all()^seen;
                for(U s=f;s;)d[i][pop(s)]=j;
                seen|=f;if(j+1<t)f=g.hood(f)&~seen;
            }
            if(!(far[i][t]=g.all()^seen))return false;
        }
        sort(ord,ord+g.n,[&](int i,int j){return pc(far[i][t])<pc(far[j][t]);});return true;
    }
    bool passes(int n,int u,int v)const{
        for(int k=0;k<n;k++){int i=ord[k];
            if(!(far[i][t]&far[v][max(0,t-1-d[i][u])]&far[u][max(0,t-1-d[i][v])]))return false;
        }return true;
    }
};
constexpr I T=10000000000000LL;
I lower[37],upper[37];int sf[37],coef[37];
struct Value{I lo=0,hi=0;array<int,37> c{};};
Value value(const G& g){
    Value v;v.lo=v.hi=g.n*T;v.c[1]=60*g.n;
    for(int u=0;u<g.n;u++)for(U s=g.a[u]&~(bit(u)-1);s;){
        int p=pc(g.a[u])*pc(g.a[pop(s)]);
        v.lo-=2*upper[p];v.hi-=2*lower[p];v.c[sf[p]]-=2*coef[p];
    }return v;
}
struct Maximum{
    long long total=0,ties=0;G g;Value v;int rank=0;
    void update(const G& h,const Value& w,int k){
        ++total;
        if(!ties||w.lo>v.hi){v=w;g=h;rank=k;ties=1;}
        else if(w.hi>=v.lo){
            if(w.c!=v.c)throw runtime_error("overlap of unequal radical forms");
            ++ties;
        }
    }
    void report(const char* label)const{
        cout<<label<<" tested="<<total<<" maximizers="<<ties<<" rank="<<rank<<" n="<<g.n<<" radius="<<g.radius()
            <<" S enclosure / "<<T<<": "<<v.lo<<" "<<v.hi<<"; 60*S =";
        for(int i=1;i<=36;i++)if(v.c[i])cout<<" ("<<v.c[i]<<")sqrt("<<i<<")";cout<<endl;g.show();
    }
};
Maximum all,high;
struct Stage{
    DB db;int k;long long n4=0,ntarget=0;
    void save(const G& g){
        if(!fresh(db,g))return;
        int b=g.n-2*g.radius();if(b<0||b>4)throw runtime_error("bad radius filter");
        if(b!=4)return;++n4;
        int leaves=0,degSum=0;
        for(int i=0;i<g.n;i++){int d=pc(g.a[i]);leaves+=d==1;degSum+=d;}
        if(degSum!=2*(k+g.n-1))throw runtime_error("rank mismatch");
        Value w=value(g);
        if(w.lo>4*T){cout<<"COUNTEREXAMPLE rank="<<k<<" n="<<g.n<<" radius="<<g.radius()<<" S in ["<<w.lo<<","<<w.hi<<"]/"<<T<<endl;g.show();exit(0);}
        if(w.hi>4*T)throw runtime_error("threshold interval inconclusive");
        all.update(g,w,k);if(k>=13&&leaves<=2){high.update(g,w,k);++ntarget;}
    }
    bool probe(G& g,U a,U b){
        Dists d;if(!d.init(g))return false;
        U el=0;for(int i=0;i<g.n;i++)if(pc(g.a[i])<6)el|=bit(i);
        for(U s=a&el;s;){int u=pop(s);U vs=b&el&~(bit(u)|g.a[u]);
            if(b&bit(u))vs&=~((bit(u)-1)&a);
            while(vs){int v=pop(vs);if(!d.passes(g.n,u,v))continue;
                g.edge(u,v);if(reduced(g))save(g);g.del(u,v);
            }
        }return true;
    }
    void generate(G& g){
        probe(g,g.all(),g.all());auto c=chains(g);
        vector<pair<int,int>> choices;
        for(int i=0;i<(int)c.size();i++)if(c[i].len>=2){
            for(int l=c[i].len+2;l<=9;l+=2){
                G h=g;U a=expand(h,c[i],l);
                if(!probe(h,a,l<=6?h.all():a))break;
                if(l<=6)choices.emplace_back(i,l);
            }
        }
        for(int i=0;i<(int)choices.size();i++){
            auto [u,l]=choices[i];G h=g;U a=expand(h,c[u],l);
            for(int j=i+1;j<(int)choices.size();j++){
                auto [v,m]=choices[j];if(u==v)continue;G z=h;U b=expand(z,c[v],m);probe(z,a,b);
            }
        }
    }
};
int main(){
    for(int i=1;i<=6;i++)for(int j=i;j<=6;j++){
        int p=i*j;I z=sqrtl((long double)T*T/p);
        auto sq=[&](I x){return (__int128)x*x*p;};__int128 t2=(__int128)T*T;
        while(sq(z)>t2)--z;while(sq(z+1)<=t2)++z;lower[p]=z;upper[p]=z+(sq(z)!=t2);
        int a=1;for(int h=2;h*h<=p;h++)if(p%(h*h)==0)a=h;
        int s=p/(a*a);if(60%(a*s))throw runtime_error("radical denominator");
        sf[p]=s;coef[p]=60/(a*s);
    }
    DB parents;string line;while(getline(cin,line)){
        istringstream f(line);G g;f>>g.n;int u,v;while(f>>u>>v)g.edge(u,v);fresh(parents,g);
    }
    if(parents.size()!=374)throw runtime_error("seed count");
    for(int k=1;k<=40;k++){
        Stage s;s.k=k;
        if(k==2)for(int n=4;n<=6;n++){G g;g.n=n;for(int i=0;i<n;i++)g.edge(i,(i+1)%n);s.probe(g,g.all(),g.all());}
        for(auto& q:parents){G g;g.n=q.second.size()/2;memcpy(g.a,q.second.data(),8*g.n);s.generate(g);}
        cout<<k<<" b<=4:"<<s.db.size()<<" b=4:"<<s.n4<<" target:"<<s.ntarget<<endl;
        if(s.db.empty()){all.report("all b=4");high.report("high rank, <=2 leaves");return 0;}
        parents.swap(s.db);
    }
    throw runtime_error("rank cap before exhaustion");
}
'''
with TemporaryDirectory(prefix="randic4-check-") as tmp:
    wd=Path(tmp)
    (wd/"s.cpp").write_text(code)
    subprocess.run(["g++","-O3","-std=c++17","-march=native",str(wd/"s.cpp"),"-o",str(wd/"s")],check=True)
    try:
        p=subprocess.run([str(wd/"s")],input='\n'.join(seeds())+'\n',capture_output=True,text=True,timeout=277)
        print(p.stdout,p.stderr,flush=True)
        p.check_returncode()
    except subprocess.TimeoutExpired as e:
        print((e.stdout or b'').decode(),"\nCross-check timed out; only the printed ranks finished.")
```
