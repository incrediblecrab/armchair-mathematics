```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <tuple>
#include <vector>
using namespace std;
using I = int64_t;
using A = array<I,5>; // four free coefficients, then a constant numerator
using V = array<I,4>;
using Bits = array<uint64_t,4>;
using Clock = chrono::steady_clock;
I mod(I a,I q){return (a%q+q)%q;}
int pc(uint64_t a){return __builtin_popcountll(a);}
A add(A a,const A&b,int sign,I q){
    for(int j=0;j<5;j++) a[j]+=sign*b[j];
    a[4]=mod(a[4],q); return a;
}
struct Plane{
    V v; I b,d; // primitive v, equation v.t=b/d modulo one
    bool operator<(const Plane&o)const{return tie(v,d,b)<tie(o.v,o.d,o.b);}
};
using Arr=map<Plane,int>;
void insertplane(Arr &e,Plane h,int id){
    auto [it,ok]=e.emplace(h,id);
    if(!ok)it->second=min(it->second,id);
}
void split(Arr&e,V v,I b,I d,int id){
    I g=0; for(I x:v)g=gcd(g,x);
    if(!g)return;
    for(I x:v)if(x){if(x<0){for(I &y:v)y=-y;b=-b;}break;}
    for(I &y:v)y/=g;
    b=mod(b,d);
    for(I k=0;k<g;k++){
        I num=b+k*d,den=d*g,z=gcd(num,den);
        insertplane(e,{v,num/z,den/z},id);
    }
}
struct Flat{int p; I q; vector<A> ds,guards;};
Arr arrangement(const Flat&f,int degree){
    set<A>sums;
    for(int i=0;i<8;i++)for(int j=0;j<=i;j++){
        A s=add(f.ds[i],f.ds[j],1,f.q);
        if(degree==2)sums.insert(s);
        else for(int k=0;k<=j;k++)sums.insert(add(s,f.ds[k],1,f.q));
    }
    Arr E;
    for(auto i=sums.begin();i!=sums.end();++i)
        for(auto j=sums.begin();j!=i;++j){
            A a=add(*i,*j,-1,f.q); V v;copy_n(a.begin(),4,v.begin());
            split(E,v,-a[4],f.q,0);
        }
    int id=0; V prev{};
    for(auto &[h,i]:E){if(h.v!=prev){++id;prev=h.v;}i=id;}
    return E;
}
I egcd(I a,I b,I&x,I&y){
    if(!b){x=a<0?-1:1;y=0;return abs(a);}
    I u,v,g=egcd(b,a%b,u,v);x=v;y=u-(a/b)*v;return g;
}
struct Slice{
    int p; I b,d; array<V,4> U{};
    Slice(int dim,const Plane&h):p(dim),b(h.b),d(h.d){
        V a=h.v;for(int j=0;j<p;j++)U[j][j]=1;
        for(int j=1;j<p;j++)if(a[j]){
            I s,t,g=egcd(a[0],a[j],s,t);
            for(int i=0;i<p;i++){
                I z=U[i][0],w=U[i][j];
                U[i][0]=s*z+t*w;U[i][j]=(-a[j]/g)*z+(a[0]/g)*w;
            }
            a[0]=g;a[j]=0;
        }
        if(a[0]!=1)abort();
    }
    V trans(const V&v)const{
        V w{};for(int j=0;j<p;j++)for(int i=0;i<p;i++)w[j]+=v[i]*U[i][j];
        return w;
    }
    A point(const A&a,I old,I q)const{
        V v;copy_n(a.begin(),4,v.begin());V w=trans(v);
        A z{};for(int j=1;j<p;j++)z[j-1]=w[j];
        z[4]=mod(a[4]*(q/old)+w[0]*b*(q/d),q);return z;
    }
    Flat flat(const Flat&f)const{
        Flat z{p-1,lcm(f.q,d),{},{}};
        for(auto a:f.ds)z.ds.push_back(point(a,f.q,z.q));
        for(auto a:f.guards)z.guards.push_back(point(a,f.q,z.q));
        return z;
    }
    Arr arrangement_below(const Arr&E)const{
        Arr z;
        for(const auto &[h,id]:E){
            V w=trans(h.v),v{};
            for(int j=1;j<p;j++)v[j-1]=w[j];
            I q=lcm(d,h.d);
            split(z,v,h.b*(q/h.d)-w[0]*b*(q/d),q,id);
        }
        return z;
    }
};
Bits sub[256]; int card[256];
int scanpool(const Flat&f,int&na){
    // For shift s, src[s] records precisely the i with d_i+s in D.
    map<A,int> ids;int dif[8][8],src[64]={},mult[256]={},stab=0;
    for(int i=0;i<8;i++)for(int j=0;j<8;j++){
        A a=add(f.ds[j],f.ds[i],-1,f.q);
        auto [it,ok]=ids.emplace(a,ids.size());
        dif[i][j]=it->second;src[it->second]|=1<<i;
    }
    for(int s=0;s<(int)ids.size();s++){
        int m=src[s];stab+=(m==255);
        for(int y=m;y;y=(y-1)&m)mult[y]++;
    }
    for(int y=1;y<256;y++)mult[y]/=stab;
    mult[0]=8; // only its eligibility, not its multiplicity, is used
    Bits good[9][9]{}; int cnt[9][9]{};
    bool built[9][9]{};
    int best=0;na=0;
    for(int x=1;x<256;x++){
        int k=card[x],r=mult[x];if(k<3 || r<3)continue;
        Bits &allowed=good[k][r];
        if(!built[k][r]){
            built[k][r]=1;
            for(int y=0;y<256;y++)if(mult[y]>=3 &&
                    (card[y]<k || (card[y]==k && mult[y]>=r))){
                allowed[y/64]|=uint64_t(1)<<(y%64);cnt[k][r]++;
            }
        }
        int common=1<<k;
        if(common+r*(cnt[k][r]-common)<=256)continue;
        int b=__builtin_ctz(x),rows[8],nr=0,size=0;
        for(int i=0;i<8;i++){
            if(x&~src[dif[b][i]])continue;
            Bits a=allowed;bool duplicate=false;
            for(int t=0;t<nr;t++){
                int m=src[dif[i][rows[t]]];
                if(m==255){duplicate=true;break;}
                for(int j=0;j<4;j++)a[j]&=~sub[m][j];
            }
            if(!duplicate){rows[nr++]=i;for(auto u:a)size+=pc(u);}
        }
        if(nr!=r)abort();
        if(size>256){na++;best=max(best,size);}
    }
    return best;
}
using Edge=uint64_t;
map<vector<Edge>,bool> cache;
int nbasis=0,failed=0;
bool color(const Flat&f){
    // Translate an anchor point to 0. Every omission in its pool is then
    // supported on D-D. Host identities on D-D require only triple sums.
    vector<A> pts;set<A> seen;
    for(auto a:f.ds)for(auto b:f.ds){
        A c=add(a,b,-1,f.q);if(seen.insert(c).second)pts.push_back(c);
    }
    map<A,Edge> hosts;
    for(int i=0;i<(int)pts.size();i++)for(auto a:f.ds)
        hosts[add(pts[i],a,-1,f.q)]|=Edge(1)<<i;
    vector<Edge> edges;for(auto [h,s]:hosts)edges.push_back(s);
    sort(edges.begin(),edges.end());edges.erase(unique(edges.begin(),edges.end()),edges.end());
    vector<Edge> maxedges;
    for(auto e:edges){
        bool subedge=false;
        for(auto h:edges)if(e!=h && !(e&~h)){subedge=true;break;}
        if(!subedge)maxedges.push_back(e);
    }
    auto it=cache.find(maxedges);if(it!=cache.end())return it->second;
    int n=pts.size(),m=maxedges.size();
    vector<vector<int>> inc(n);
    for(int j=0;j<m;j++)for(int i=0;i<n;i++)if(maxedges[j]>>i&1)inc[i].push_back(j);
    mt19937 rng(193041);vector<int> order(n),col(n);iota(order.begin(),order.end(),0);
    for(int tr=0;tr<250;tr++){
        shuffle(order.begin(),order.end(),rng);
        vector<vector<int>> spans(m,vector<int>{0});bool ok=true;
        for(int i:order){
            bool used[256]={};for(int j:inc[i])for(int a:spans[j])used[a]=true;
            int choices[256],c=0;for(int a=1;a<256;a++)if(!used[a])choices[c++]=a;
            if(!c){ok=false;break;}int v=col[i]=choices[rng()%c];
            for(int j:inc[i]){
                auto &ss=spans[j];int len=ss.size();
                for(int k=0;k<len;k++)ss.push_back(ss[k]^v);
            }
        }
        if(!ok)continue;
        // Independent verification on ALL hosts, not just maximal ones.
        for(auto [h,e]:hosts){
            set<int> s{0};for(int i=0;i<n;i++)if(e>>i&1){
                auto old=s;for(int z:old)s.insert(z^col[i]);
            }
            if((int)s.size()!=(1<<pc(e)))abort();
        }
        nbasis++;return cache[maxedges]=true;
    }
    if(failed++<5){
        cout<<"UNCERTIFIED p="<<f.p<<" q="<<f.q<<" Dforms";
        for(auto a:f.ds){cout<<" [";for(auto x:a)cout<<x<<",";cout<<"]";}cout<<endl;
    }
    return cache[maxedges]=false;
}
struct Stat{I visited=0,bad=0,surv=0,anchors=0,triple=0,colored=0;int maxpool=0;} st;
auto start=Clock::now();I ticks=0;
void walk(const Flat&f,const Arr&E,int lo,bool triple){
    if((++ticks&2047)==0 && chrono::duration<double>(Clock::now()-start).count()>255)
        throw 1;
    if(!triple){
        ++st.visited;
        set<A>d(f.ds.begin(),f.ds.end());
        bool invalid=d.size()!=8;
        for(auto a:f.guards)invalid|=d.count(a)!=0;
        if(invalid){++st.bad;return;} // all specializations also invalid
        int na,best=scanpool(f,na);
        if(na){
            st.surv++;st.anchors+=na;st.maxpool=max(st.maxpool,best);
            Arr Q=arrangement(f,3);
            // No still-nonconstant pair equality may become true in this
            // refinement. Its descendants inherit id -1 and cannot branch.
            for(auto [h,id]:E)insertplane(Q,h,-1);
            walk(f,Q,0,true);
        }
    }else{
        st.triple++;
        if(color(f))st.colored++;
    }
    // A component has a unique path: take the least id among the new
    // equalities at the target, and then its unique connected hyperplane.
    // Equal nonnegative ids always correspond to parallel disjoint planes.
    set<tuple<V,I,I>> orbits;
    for(auto &[h,id]:E){
        if(id<lo)continue;
        auto key=make_tuple(h.v,h.d,mod(h.b,gcd(h.d,f.q)));
        if(!orbits.insert(key).second)continue;
        Slice s(f.p,h);
        Flat z=s.flat(f);
        Arr below;if(z.p)below=s.arrangement_below(E);
        walk(z,below,id+1,triple);
    }
}
void run(int m,int full,vector<int> runs){
    vector<int> lens(full,m);lens.insert(lens.end(),runs.begin(),runs.end());
    int p=(int)lens.size()-1+!m;
    Flat f{p,m?m:1,{},{}};
    for(int i=0;i<(int)lens.size();i++){
        auto a=[&](int j){A t{};if(i)t[i-1]=1;
            if(m)t[4]=mod(j,m);else t[p-1]=j;return t;};
        for(int j=0;j<lens[i];j++)f.ds.push_back(a(j));
        if(i>=full){f.guards.push_back(a(-1));f.guards.push_back(a(lens[i]));}
    }
    st={};cout<<"T "<<m<<":"<<full<<":";for(int a:runs)cout<<a;
    cout<<" dim "<<p<<flush;
    bool complete=true;
    try{walk(f,arrangement(f,2),0,false);}catch(int){complete=false;}
    cout<<(complete?" COMPLETE ":" PARTIAL ")<<"pair-visits "<<st.visited
        <<" invalid-pruned "<<st.bad<<" valid "<<st.visited-st.bad
        <<" surviving "<<st.surv<<" surviving-anchor-visits "<<st.anchors
        <<" largest-surviving-pool "<<st.maxpool<<" triple-visits "<<st.triple
        <<" certified "<<st.colored<<" cumulative-distinct-bases "<<nbasis
        <<" cumulative-uncertified "<<failed<<endl;
    if(!complete)exit(0);
}
int main(){
    for(int m=0;m<256;m++){
        card[m]=pc(m);for(int y=m;;y=(y-1)&m){
            sub[m][y/64]|=uint64_t(1)<<(y%64);if(!y)break;
        }
    }
    using T=tuple<int,int,int,vector<int>>;vector<T> ts;
    for(int m=0;m<=7;m++)if(m!=1)
      for(int f=(m?1:0);f<=(m?8/m:0);f++)
        for(int a=1;a<=8;a++)for(int b=0;b<=a;b++)for(int c=0;c<=b;c++){
            if(m*f+a+b+c!=8 || (m && a>=m))continue;
            vector<int> r{a};if(b)r.push_back(b);if(c)r.push_back(c);
            ts.emplace_back(int(r.size())+f-1+!m,m,f,r);
        }
    sort(ts.begin(),ts.end());
    for(auto [p,m,f,r]:ts)run(m,f,r);
}
'''
with TemporaryDirectory(prefix="host8_") as tmp:
    path = Path(tmp)
    (path/"main.cc").write_text(src)
    subprocess.run(["c++","-std=c++17","-O3",str(path/"main.cc"),"-o",str(path/"scan")],check=True)
    subprocess.run([str(path/"scan")],check=True,timeout=270)
```
