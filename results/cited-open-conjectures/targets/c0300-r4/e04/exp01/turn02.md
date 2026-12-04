```python
import ctypes, os, shutil, subprocess, tempfile, time
from pathlib import Path
import networkx as nx

work = Path(tempfile.mkdtemp(prefix="htlp_"))
cc = shutil.which("g++") or shutil.which("clang++")
print("Private work directory:", work, "compiler:", cc, flush=True)
if not cc:
    raise RuntimeError("No C++ compiler")
source = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <fstream>
#include <functional>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using K=string;
using E=pair<int,int>;
using VE=vector<E>;
using Mask=unsigned;
using LL=long long;
using Rat=pair<LL,LL>;
const int N=24;
using Perm=array<int,N>;
using Clock=chrono::steady_clock;
Clock::time_point deadline;
void check(){if(Clock::now()>deadline) throw runtime_error("time budget");}
int (*plan)(int,const unsigned char*);
string dir;
vector<K> layers[N+1];
VE unpack(const K& s){
    VE e; for(int i=0;i<(int)s.size();i+=2)e.emplace_back(s[i],s[i+1]);return e;
}
K pack(VE e){
    for(auto& [a,b]:e) if(a>b)swap(a,b);
    sort(e.begin(),e.end()); K s;for(auto [a,b]:e){s+=char(a);s+=char(b);}return s;
}
struct Canon{
    int n;VE es; array<array<int,3>,N> nb{}; K best;vector<Perm>* aut;
    Canon(int n,VE es,vector<Perm>* aut=nullptr):n(n),es(es),aut(aut){
        array<int,N> d{};for(auto [u,v]:es){nb[u][d[u]++]=v;nb[v][d[v]++]=u;}
        Perm c{}; visit(c,1);
    }
    void visit(Perm c,int nc){
        array<int,N> ord{},size{};
        for(int i=0;i<n;++i)ord[i]=i;
        while(true){
            array<unsigned,N> sig{};
            for(int i=0;i<n;++i){
                auto a=nb[i];int x=c[a[0]],y=c[a[1]],z=c[a[2]];
                if(x>y)swap(x,y);if(y>z)swap(y,z);if(x>y)swap(x,y);
                sig[i]=(((c[i]*32+x)*32+y)*32+z);
            }
            sort(ord.begin(),ord.begin()+n,[&](int a,int b){return sig[a]<sig[b];});
            int t=-1;unsigned prev=~0u;size.fill(0);
            for(int i=0;i<n;++i){int u=ord[i];if(sig[u]!=prev){++t;prev=sig[u];}
                ++size[t];c[u]=t;}
            ++t;if(t==nc)break;nc=t;
        }
        if(nc==n){
            VE e;for(auto [u,v]:es)e.emplace_back(c[u],c[v]);K key=pack(e);
            if(best.empty()||key<best){best=key;if(aut)aut->clear();}
            if(aut&&best==key)aut->push_back(c);
            return;
        }
        int i=-1;for(int j=0;j<nc;++j)if(size[j]>1&&(i<0||size[j]<size[i]))i=j;
        for(int v=0;v<n;++v)if(c[v]==i){
            Perm b=c;for(int u=0;u<n;++u)if(c[u]>i||(c[u]==i&&u!=v))++b[u];
            visit(b,nc+1);
        }
    }
};
int pairs_count(const VE& es){
    int d=0;for(int i=1;i<(int)es.size();++i)d+=es[i]==es[i-1];return d;
}
void layer(int n){
    if(!layers[n].empty())return;
    if(n==2){layers[2]={pack({{0,1},{0,1},{0,1}})};return;}
    string file=dir+"/k"+to_string(n)+".bin";
    ifstream in(file,ios::binary);
    if(in){
        K key(3*n,0);while(in.read(&key[0],key.size()))layers[n].push_back(key);
        if(!in.eof()||in.gcount()||layers[n].empty())throw runtime_error("bad kernel cache");
        return;
    }
    layer(n-2);set<K> good,bad;int lim=max(2,(24-n)/2);
    for(const K& parent:layers[n-2]){
        check();VE e=unpack(parent);int m=e.size(),d=pairs_count(e),x=n-2,y=n-1;
        for(int i=0;i<m;++i){
            if(i&&e[i]==e[i-1])continue;
            auto [a,b]=e[i];
            VE f=e;f.erase(f.begin()+i);f.insert(f.end(),{{a,x},{x,y},{x,y},{y,b}});
            if(pairs_count(unpack(pack(f)))<=lim)good.insert(Canon(n,f).best);
            if(d>2)continue;
            for(int j=i+1;j<m;++j){
                if(j>i+1&&e[j]==e[j-1])continue;
                VE h;for(int l=0;l<m;++l)if(l!=i&&l!=j)h.push_back(e[l]);
                if(pairs_count(h))continue;
                auto [c,b2]=e[j];h.insert(h.end(),{{a,x},{b,x},{c,y},{b2,y},{x,y}});
                K key=Canon(n,h).best;
                if(!good.count(key)&&!bad.count(key)){
                    int ok=plan(n,(const unsigned char*)key.data());
                    if(ok<0)throw runtime_error("planarity callback");
                    (ok?good:bad).insert(key);
                }
            }
        }
    }
    layers[n].assign(good.begin(),good.end());
    string tmp=file+".tmp";ofstream out(tmp,ios::binary);
    for(auto& k:good)out.write(k.data(),k.size());
    out.close();if(!out||rename(tmp.c_str(),file.c_str()))throw runtime_error("kernel cache write");
    printf("KERNELS %d retained=%zu simple=%zu\n",n,good.size(),
           count_if(good.begin(),good.end(),[](auto& k){return !pairs_count(unpack(k));}));fflush(stdout);
}
Rat rat(LL a,LL b){LL g=gcd(a,b);return {a/g,b/g};}
int bit(Mask b){return __builtin_ctz(b);}
void bk(const array<Mask,N>& co,Mask r,Mask p,Mask x,vector<Mask>& out){
    if(!(p|x)){out.push_back(r);return;}
    Mask candidates=p&~co[bit(p|x)];
    while(candidates){Mask b=candidates&-candidates;candidates^=b;int v=bit(b);
        bk(co,r|b,p&co[v],x&co[v],out);p^=b;x|=b;}
}
bool scale(const vector<double>& a,vector<LL>& z){
    for(int d=1;d<=10000;++d){
        bool ok=true;z.clear();
        for(double x:a){LL v=llround(d*x);
            if(v<0||abs(d*x-v)>1e-6){ok=false;break;}z.push_back(v);}
        if(ok)return true;
    }return false;
}
struct Cert{Rat q;vector<LL>w,y;LL M,H;};
bool simplex(int n,const vector<Mask>& sets,bool bland,Cert& cert){
    int m=sets.size(),s=n+1;
    vector<double> tab((m+1)*s);auto row=[&](int i){return tab.data()+i*s;};
    vector<int> bas(m),col(n);iota(col.begin(),col.end(),0);
    for(int i=0;i<m;++i){bas[i]=n+i;auto a=row(i);a[n]=1;
        for(Mask t=sets[i];t;t&=t-1)a[bit(t)]=1;}
    double* obj=row(m);fill(obj,obj+n,-1);
    for(int it=0;;++it){
        if(it>(bland?12000:160))return false;
        int j=-1;
        for(int h=0;h<n;++h)if(obj[h]<-1e-9 &&
            (j<0||(bland?col[h]<col[j]:obj[h]<obj[j]-1e-10)))j=h;
        if(j<0)break;
        int i=-1;double best=0;
        for(int r=0;r<m;++r){
            auto a=row(r);if(a[j]<=1e-9)continue;double t=a[n]/a[j];
            if(i<0||t<best-1e-9||(abs(t-best)<=1e-9&&bas[r]<bas[i])){best=t;i=r;}
        }
        if(i<0)return false;double* p=row(i);double div=p[j];p[j]=1;
        for(int h=0;h<=n;++h)p[h]/=div;
        for(int r=0;r<=m;++r)if(r!=i){auto a=row(r);double f=a[j];
            if(abs(f)<1e-12){a[j]=0;continue;}a[j]=0;
            for(int h=0;h<=n;++h)a[h]-=f*p[h];}
        swap(bas[i],col[j]);
    }
    vector<double>w(n),y(m);
    for(int i=0;i<m;++i)if(bas[i]<n)w[bas[i]]=row(i)[n];
    for(int j=0;j<n;++j)if(col[j]>=n)y[col[j]-n]=obj[j];
    if(!scale(w,cert.w)||!scale(y,cert.y))return false;
    LL M=0,T=0;vector<LL>cover(n);
    for(int i=0;i<m;++i){LL weight=0,z=cert.y[i];T+=z;
        for(Mask t=sets[i];t;t&=t-1){int v=bit(t);weight+=cert.w[v];cover[v]+=z;}
        M=max(M,weight);}
    LL H=*min_element(cover.begin(),cover.end()),W=accumulate(cert.w.begin(),cert.w.end(),0LL);
    if(!M||!H||rat(W,M)!=rat(T,H))return false;
    cert.q=rat(W,M);cert.M=M;cert.H=H;return true;
}
void printgraph(int n,const VE& e){printf(" n=%d E=",n);
    for(auto [u,v]:e)printf("%d-%d,",u,v);}
int cur_n=0;LL skip0=0,ordinal=0,tested=0,tight=0;
map<Rat,LL> hist;set<Rat> shown;
LL exactmwis(Mask s,const array<Mask,N>& adj,const vector<LL>& w){
    if(!s)return 0;int v=bit(s);s&=s-1;
    return max(exactmwis(s,adj,w),w[v]+exactmwis(s&~adj[v],adj,w));
}
void solve(int n,const VE& e){
    if(ordinal<skip0){++ordinal;return;}
    if(!(ordinal%128))check();
    Mask full=(1u<<n)-1;array<Mask,N>adj{},co{};
    for(auto [a,b]:e){if(a==b||(adj[a]&(1u<<b)))throw runtime_error("not simple");
        adj[a]|=1u<<b;adj[b]|=1u<<a;}
    for(auto [a,b]:e)if(adj[a]&adj[b])throw runtime_error("triangle");
    for(int v=0;v<n;++v){if(__builtin_popcount(adj[v])>3)throw runtime_error("degree");
        co[v]=full^(adj[v]|(1u<<v));}
    vector<Mask> sets;bk(co,0,full,0,sets);int alpha=0;
    for(auto s:sets)alpha=max(alpha,__builtin_popcount(s));
    if(8*alpha<3*n){
        if(exactmwis(full,adj,vector<LL>(n,1))!=alpha)throw runtime_error("alpha mismatch");
        printf("INDEPENDENCE COUNTEREXAMPLE alpha=%d",alpha);printgraph(n,e);puts("");
        throw runtime_error("witness");}
    if(8*alpha==3*n){++tight;++ordinal;return;}
    Cert c;if(!simplex(n,sets,false,c)&&!simplex(n,sets,true,c)){
        printf("UNCERTIFIED");printgraph(n,e);puts("");throw runtime_error("LP unresolved");}
    for(int i=0;i<(int)sets.size();++i)if(c.y[i])
        for(Mask t=sets[i];t;t&=t-1)if(adj[bit(t)]&sets[i])throw runtime_error("bad cover");
    auto [a,b]=c.q;
    if(3*a>8*b||((a*5>13*b)&&!shown.count(c.q))){
        shown.insert(c.q); printf("EXACT %lld/%lld alpha=%d",a,b,alpha);printgraph(n,e);
        printf(" w=");for(auto u:c.w)printf("%lld,",u);
        printf(" M=%lld cover(mask:multiplicity)=",c.M);
        for(int i=0;i<(int)sets.size();++i)if(c.y[i])printf("%x:%lld,",sets[i],c.y[i]);
        printf(" mincover=%lld\n",c.H);fflush(stdout);
    }
    if(3*a>8*b){
        LL W=accumulate(c.w.begin(),c.w.end(),0LL),M=exactmwis(full,adj,c.w);
        if(M!=c.M||8*M>=3*W)throw runtime_error("separator failed");
        printf("COUNTEREXAMPLE INDEPENDENTLY VERIFIED M=%lld W=%lld\n",M,W);
        throw runtime_error("witness");}
    ++hist[c.q];++tested;++ordinal;
}
struct Expand{
    int k,n,m;VE B;vector<int> mult,lo,hi,s;vector<vector<int>> perms,opts;
    vector<array<int,3>> tri;vector<array<int,3>> vals;
    Expand(int k,int n,const K& key):k(k),n(n){
        VE e=unpack(key);if(n-k<2*pairs_count(e)&&k!=2)return;
        for(auto uv:e){if(B.empty()||B.back()!=uv){B.push_back(uv);mult.push_back(0);}++mult.back();}
        m=B.size();s.resize(m);opts.resize(m);lo.resize(m+1);hi.resize(m+1);
        array<array<int,N>,N> id{};for(auto& r:id)r.fill(-1);
        for(int i=0;i<m;++i){auto [a,b]=B[i];id[a][b]=id[b][a]=i;}
        for(int i=0;i<m;++i){auto [a,b]=B[i];
            for(int c=b+1;c<k;++c)if(id[a][c]>=0&&id[b][c]>=0)
                tri.push_back({i,id[a][c],id[b][c]});}
        if(n==k){if(!pairs_count(e)&&tri.empty())solve(n,e);return;}
        for(int u=0;u<3;++u)for(int v=0;v<3;++v)for(int z=0;z<3;++z)vals.push_back({u,v,z});
        for(int i=m-1;i>=0;--i){
            int d=mult[i];for(int c=0;c<27;++c){auto [a,b,z]=vals[c];
                if((d==1&&(b||z))||(d==2&&z)||(d>=2&&(b<a||a+b<2))||
                   (d==3&&z<b))continue;
                opts[i].push_back(c);}
            int l=99,h=-1;for(int c:opts[i]){auto [a,b,z]=vals[c];
                l=min(l,a+b+z);h=max(h,a+b+z);}
            lo[i]=lo[i+1]+l;hi[i]=hi[i+1]+h;}
        if(n-k<lo[0]||n-k>hi[0])return;
        if((int)tri.size()>3*(n-k))return;
        vector<Perm> aut;Canon c(k,e,&aut);
        if(c.best!=key)throw runtime_error("noncanonical kernel");
        set<vector<int>> unique;
        for(auto f:aut){vector<int> p;for(auto [a,b]:B)p.push_back(id[f[a]][f[b]]);unique.insert(p);}
        perms.assign(unique.begin(),unique.end());gen(0,n-k);
    }
    void gen(int i,int left){
        if(left<lo[i]||left>hi[i])return;
        if(i<m){for(int c:opts[i]){auto [a,b,z]=vals[c];s[i]=c;gen(i+1,left-a-b-z);}return;}
        for(auto tr:tri)if(s[tr[0]]<9&&s[tr[1]]<9&&s[tr[2]]<9)return;
        for(auto& p:perms){for(int j=0;j<m;++j){
            if(s[p[j]]<s[j])return;if(s[p[j]]>s[j])break;}}
        VE e;int next=k;for(int j=0;j<m;++j){auto [a,b]=B[j];
            for(int h=0;h<mult[j];++h){int t=a;
                for(int l=0;l<vals[s[j]][h];++l){e.emplace_back(t,next);t=next++;}
                e.emplace_back(t,b);}}
        if(next!=n)throw runtime_error("size");solve(n,e);
    }
};
void status(const char* label){
    printf("%s n=%d next_ordinal=%lld newly_certified=%lld tight_skipped=%lld histogram=",
        label,cur_n,ordinal,tested,tight);
    for(auto [q,count]:hist)printf("%lld/%lld:%lld ",q.first,q.second,count);
    puts("");fflush(stdout);
}
extern "C" int run(const char* path,int first,int last,long long skip,int seconds,
                    int(*cb)(int,const unsigned char*)){
    dir=path;plan=cb;deadline=Clock::now()+chrono::seconds(seconds);
    try{
        for(cur_n=first;cur_n<=last;++cur_n){
            skip0=(cur_n==first?skip:0);ordinal=tested=tight=0;hist.clear();
            for(int k=2;k<=cur_n;k+=2){
                layer(k);for(auto& key:layers[k]){check();Expand(k,cur_n,key);}
            }
            if(ordinal<skip0)throw runtime_error("invalid resume ordinal");status("EXHAUSTED");
        }
    }catch(const exception& e){printf("STOP: %s\n",e.what());status("PARTIAL");return 1;}
    return 0;
}
'''
(work/"search.cpp").write_text(source)
subprocess.run([cc,"-O3","-std=c++17","-shared","-fPIC",str(work/"search.cpp"),
                "-o",str(work/"search.so")],check=True)
driver = r'''
import ctypes, sys
from pathlib import Path
import networkx as nx
def search(work,first,last,skip,seconds):
    P=ctypes.POINTER(ctypes.c_ubyte)
    CB=ctypes.CFUNCTYPE(ctypes.c_int,ctypes.c_int,P)
    @CB
    def plan(n,ptr):
        try:
            e=bytes(ptr[:3*n])
            return int(nx.check_planarity(nx.Graph(zip(e[::2],e[1::2])))[0])
        except Exception as exc:
            print("Planarity failure:",repr(exc),flush=True)
            return -1
    lib=ctypes.CDLL(str(work/"search.so"))
    lib.run.argtypes=[ctypes.c_char_p,ctypes.c_int,ctypes.c_int,ctypes.c_longlong,
                      ctypes.c_int,CB]
    return lib.run(str(work).encode(),first,last,skip,seconds,plan)
if __name__=="__main__":
    search(Path(__file__).parent,*map(int,sys.argv[1:]))
'''
(work/"driver.py").write_text(driver)
# Reproduce the preceding census at n=14,15 before advancing.
subprocess.run([os.sys.executable,str(work/"driver.py"),"14","24","0","260"],check=True)
```
