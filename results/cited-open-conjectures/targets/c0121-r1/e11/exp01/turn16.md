```python
from functools import cache
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# Resume the coefficient checks, not just the support checks. Each group has
# a common pattern of nonzero entries. Products of positive interval bounds
# therefore enclose the actual row coefficients for every represented pair.
cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <memory>
#include <numeric>
#include <tuple>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t; using W=__uint128_t; using K=int64_t;
using S=array<int,3>; using F=array<U,16>; using V=vector<int>;
double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
double stop; void tick(){if(now()>stop)throw 1;}
template<class T>struct H{size_t operator()(T const&a)const{U h=17;for(auto x:a)h=(h^(U)x)*0x9e3779b185ebca87ULL;return h^(h>>32);}};
struct Rep{U n;int seed;K k;};
template<class T>using Dict=unordered_map<T,Rep,H<T>>;
template<class T>void put(Dict<T>&d,T v,Rep r){auto[it,ok]=d.emplace(move(v),r);if(!ok)it->second.n+=r.n;}
vector<F> fs(1);vector<unsigned> masks(1);vector<U> gcds(1);unordered_map<F,int,H<F>> ids;
int fid(F const& f){
    auto it=ids.find(f);if(it!=ids.end())return it->second;unsigned m=0;U g=0;
    for(int i=0;i<16;i++)if(f[i]){g=gcd(g,f[i]);m|=1u<<i;}
    if(!m)return 0;int id=fs.size();fs.push_back(f);masks.push_back(m);gcds.push_back(g);ids[f]=id;return id;
}
void norm(V& v){
    unsigned m=0;U g=0;for(int i:v){m|=masks[i];g=gcd(g,gcds[i]);}assert(g);
    int h=__builtin_ctz(m);if(!h&&g==1)return;
    for(int&i:v)if(i){F f{};for(unsigned b=masks[i];b;b&=b-1){int k=__builtin_ctz(b);f[k-h]=fs[i][k]/g;}i=fid(f);}
}
using Poly=unordered_map<K,F>;
struct Half{
    array<vector<tuple<K,int,U>>,7> f;unordered_map<int,Poly> memo;
    Poly const& get(array<int,6> p){
        int code=0,j=-1;for(int i=0;i<6;i++){code=16*code+p[i];if(p[i]&&(j<0||f[i].size()>=f[j].size()))j=i;}
        auto it=memo.find(code);if(it!=memo.end())return it->second;Poly ans;
        if(j<0){for(auto[k,h,v]:f[6])ans[k][h]+=v;}
        else{p[j]--;auto const&prev=get(p);
            for(auto[k,h,v]:f[j])for(auto const&[l,g]:prev){auto&a=ans[k+l];
                for(int i=0;i<16;i++)if(g[i]){assert(i+h<16);W x=(W)g[i]*v+a[i+h];assert(x<=UINT64_MAX);a[i+h]=(U)x;}
            }}
        return memo.emplace(code,move(ans)).first->second;
    }
    Poly const& state(S d,S s){return get({s[0],s[1],s[2],d[0]-s[0],d[1]-s[1],d[2]-s[2]});}
};
vector<Half> LL,RR;
struct Row{S s,t;int m;};
void alloc(vector<vector<Row>>&A,vector<S>const&E,int ix,S s,S t,int m){
    if(ix==(int)E.size()){A[s[0]+s[1]+s[2]].push_back({s,t,m});return;}
    auto[i,j,w]=E[ix];int b=1;for(int k=0;k<=w;k++){alloc(A,E,ix+1,s,t,m*b);s[i]++;t[j]++;b=b*(w-k)/(k+1);}
}
using Pool=Dict<V>;
Pool pool(vector<Half>&halves,S d,vector<S>const&states){
    Pool out;
    for(int h=0;h<(int)halves.size();h++){
        auto&H=halves[h];unordered_map<K,V> by;
        for(int i=0;i<(int)states.size();i++)for(auto const&[k,f]:H.state(d,states[i])){
            auto[it,ok]=by.try_emplace(k);if(ok)it->second.resize(states.size());it->second[i]=fid(f);
        }
        for(auto&[k,v]:by){norm(v);put(out,move(v),{1,h,k});}H.memo.clear();
    }
    tick();return out;
}
Pool transfer(Pool const&C,vector<vector<pair<int,int>>>const&adj,int nt){
    Pool out;for(auto const&[v,r]:C){vector<F>a(nt);
        for(int i=0;i<(int)v.size();i++)if(v[i])for(auto[j,m]:adj[i])for(unsigned b=masks[v[i]];b;b&=b-1){
            int k=__builtin_ctz(b);W x=(W)fs[v[i]][k]*m+a[j][k];assert(x<=UINT64_MAX);a[j][k]=(U)x;}
        V f(nt);for(int j=0;j<nt;j++)f[j]=fid(a[j]);norm(f);put(out,move(f),r);}
    return out;
}
constexpr unsigned scale=1u<<22;
struct B{unsigned l,h;};
B frac(U x,U m){return {(unsigned)((W)x*scale/m),(unsigned)(((W)x*scale+m-1)/m)};}
struct Entry{vector<U>a;vector<B>b;Rep r;};
struct Node{int lo,hi,axis;vector<B>b;unique_ptr<Node> l,r;};
struct Pack{
    vector<pair<int,int>>pos;vector<Entry>es;vector<B>atom;unique_ptr<Node>root;
    unique_ptr<Node> node(int lo,int hi){
        auto n=make_unique<Node>();n->lo=lo;n->hi=hi;n->b=es[lo].b;
        for(int i=lo+1;i<hi;i++)for(size_t j=0;j<pos.size();j++){
            n->b[j].l=min(n->b[j].l,es[i].b[j].l);n->b[j].h=max(n->b[j].h,es[i].b[j].h);}
        n->axis=0;for(int j=1;j<(int)pos.size();j++)if(n->b[j].h-n->b[j].l>n->b[n->axis].h-n->b[n->axis].l)n->axis=j;
        return n;
    }
    void split(Node&n){if(n.l)return;int mid=(n.lo+n.hi)/2,j=n.axis;
        nth_element(es.begin()+n.lo,es.begin()+mid,es.begin()+n.hi,[&](Entry const&a,Entry const&b){return a.b[j].l<b.b[j].l;});
        n.l=node(n.lo,mid);n.r=node(mid,n.hi);}
};
struct Group{
    V shape;U mask=0,count=0;vector<pair<V,Rep>> raw;map<U,Pack> cache;
    Pack& get(U m){
        auto[it,ok]=cache.try_emplace(m);auto&p=it->second;if(!ok)return p;
        for(U b=m;b;b&=b-1){int t=__builtin_ctzll(b);for(unsigned z=shape[t];z;z&=z-1)p.pos.push_back({t,__builtin_ctz(z)});}
        p.atom.assign(p.pos.size(),{scale,0});Dict<vector<U>>d;
        for(auto const&[v,r]:raw){vector<U>a;U g=0;
            for(auto[t,q]:p.pos){U x=fs[v[t]][q];a.push_back(x);g=gcd(g,x);}
            if(g>1)for(U&x:a)x/=g;put(d,move(a),r);}
        for(auto const&[a,r]:d){
            U mx=*max_element(a.begin(),a.end()),mt[64]={};Entry e{a,{},r};
            for(size_t j=0;j<a.size();j++){int t=p.pos[j].first;mt[t]=max(mt[t],a[j]);}
            for(size_t j=0;j<a.size();j++){e.b.push_back(frac(a[j],mx));auto z=frac(a[j],mt[p.pos[j].first]);
                p.atom[j].l=min(p.atom[j].l,z.l);p.atom[j].h=max(p.atom[j].h,z.h);}
            p.es.push_back(move(e));}
        p.root=p.node(0,p.es.size());return p;
    }
};
map<V,Group> groups(Pool const& d){
    map<V,Group> out;for(auto const&[v,r]:d){V sh;U m=0;assert(v.size()<=64);
        for(int j=0;j<(int)v.size();j++){sh.push_back(masks[v[j]]);if(v[j])m|=U(1)<<j;}
        auto&g=out[sh];if(g.shape.empty()){g.shape=sh;g.mask=m;}g.count+=r.n;g.raw.push_back({v,r});}
    return out;
}
using C=array<U,32>;
struct Op{int i,j;};using Ops=array<vector<Op>,32>;
struct Stats{U rows=0,trips=0,boxes=0;};
void test(Pack&L,Pack&R,Node&x,Node&y,Ops const&ops,unsigned todo,Stats&st){
    if((++st.boxes&32767)==0)tick();
    unsigned active=todo|(todo<<1)|(todo>>1);C low{},high{};
    for(unsigned b=active;b;b&=b-1){int q=__builtin_ctz(b);
        U u=0,v=0;for(auto[i,j]:ops[q]){u+=(U)x.b[i].l*y.b[j].l;v+=(U)x.b[i].h*y.b[j].h;}low[q]=u;high[q]=v;}
    for(unsigned b=todo;b;b&=b-1){int q=__builtin_ctz(b);if((W)low[q]*low[q]>=(W)high[q-1]*high[q+1])todo&=~(1u<<q);}
    if(!todo)return;int nx=x.hi-x.lo,ny=y.hi-y.lo;
    if((U)nx*ny<=24){
        active=todo|(todo<<1)|(todo>>1);
        for(int i=x.lo;i<x.hi;i++)for(int j=y.lo;j<y.hi;j++){
            auto&a=L.es[i];auto&b=R.es[j];C c{};
            for(unsigned z=active;z;z&=z-1){int q=__builtin_ctz(z);W v=0;
                for(auto[h,k]:ops[q])v+=(W)a.a[h]*b.a[k];assert(v<=UINT64_MAX);c[q]=(U)v;}
            for(unsigned z=todo;z;z&=z-1){int q=__builtin_ctz(z);
                if((W)c[q]*c[q]<(W)c[q-1]*c[q+1]){
                    cout<<"BAD half IDs/keys "<<a.r.seed<<" "<<a.r.k<<" "<<b.r.seed<<" "<<b.r.k<<" index "<<q<<" normalized triple "<<c[q-1]<<" "<<c[q]<<" "<<c[q+1]<<endl;exit(3);}
            }}
        return;
    }
    if(nx>=ny){L.split(x);test(L,R,*x.l,y,ops,todo,st);test(L,R,*x.r,y,ops,todo,st);}
    else{R.split(y);test(L,R,x,*y.l,ops,todo,st);test(L,R,x,*y.r,ops,todo,st);}
}
void join(Group&f,Group&g,Stats&st){
    U m=f.mask&g.mask;if(!m)return;unsigned mask=0;
    for(U b=m;b;b&=b-1){int t=__builtin_ctzll(b);for(unsigned z=f.shape[t];z;z&=z-1)mask|=(unsigned)g.shape[t]<<__builtin_ctz(z);}
    int lo=__builtin_ctz(mask),hi=31-__builtin_clz(mask);
    assert(mask>>lo==(1u<<(hi-lo+1))-1);U mult=f.count*g.count;st.rows+=mult;st.trips+=mult*max(0,hi-lo-1);
    if(hi-lo<2)return;
    auto&L=f.get(m);auto&R=g.get(m);Ops ops;C al[64]{},ah[64]{};V ts;
    for(U b=m;b;b&=b-1)ts.push_back(__builtin_ctzll(b));
    for(int i=0;i<(int)L.pos.size();i++)for(int j=0;j<(int)R.pos.size();j++)if(L.pos[i].first==R.pos[j].first){
        int t=L.pos[i].first,q=L.pos[i].second+R.pos[j].second;ops[q].push_back({i,j});
        al[t][q]+=(U)L.atom[i].l*R.atom[j].l;ah[t][q]+=(U)L.atom[i].h*R.atom[j].h;}
    unsigned todo=0;
    for(int q=lo+1;q<hi;q++){bool good=true;
        for(int t:ts){for(int r:ts)if(r<=t&&2*(W)al[t][q]*al[r][q]<(W)ah[t][q-1]*ah[r][q+1]+(W)ah[t][q+1]*ah[r][q-1]){good=false;break;}if(!good)break;}
        if(!good)todo|=1u<<q;}
    if(todo)test(L,R,*L.root,*R.root,ops,todo,st);
}
void solve(int ci,int ip,int iq,int a,int b,int first){
    vector<S>E={{0,0,1},{1,1,1},{2,2,2}};if(a)E.push_back({ip,1-ip,a});if(b)E.push_back({1+iq,2-iq,b});
    S dl{},dr{};for(auto[l,r,w]:E){dl[l]+=w;dr[r]+=w;}
    vector<vector<Row>>A(5+a+b);alloc(A,E,0,{},{},1);Stats st;double t0=now();
    for(int h=first;h<(int)A.size();h++){
        vector<S>ss,ts;for(auto x:A[h]){ss.push_back(x.s);ts.push_back(x.t);}
        auto uniq=[](auto&v){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());};uniq(ss);uniq(ts);
        vector<vector<pair<int,int>>>adj(ss.size());
        for(auto[s,t,m]:A[h])adj[lower_bound(ss.begin(),ss.end(),s)-ss.begin()].push_back({int(lower_bound(ts.begin(),ts.end(),t)-ts.begin()),m});
        Stats local;
        try{
            auto fl=groups(transfer(pool(LL,dl,ss),adj,ts.size()));auto gr=groups(pool(RR,dr,ts));
            for(auto&[x,f]:fl)for(auto&[y,g]:gr){tick();join(f,g,local);}
        }catch(int){cout<<"RESUME "<<ci<<" "<<h<<" completed-prefix "<<st.rows<<" "<<st.trips<<endl;throw;}
        st.rows+=local.rows;st.trips+=local.trips;
        fs.resize(1);masks.resize(1);gcds.resize(1);ids.clear();
    }
    cout<<"DONE "<<ci<<" "<<ip<<" "<<iq<<" "<<a<<" "<<b<<" from "<<first<<" rows "<<st.rows<<" triples "<<st.trips<<" seconds "<<now()-t0<<endl;
}
int main(){
    for(auto hh:{&LL,&RR}){int n;cin>>n;hh->resize(n);
        for(auto&h:*hh)for(auto&f:h.f){int z;cin>>z;while(z--){K k;int j;U v;cin>>k>>j>>v;f.emplace_back(k,j,v);}}}
    int limit;cin>>limit;stop=now()+limit;int ci,i,j,a,b,s;
    while(cin>>ci>>i>>j>>a>>b>>s){try{solve(ci,i,j,a,b,s);}catch(int){break;}}
}
'''
@cache
def triang(i,j):
    if j<=i+1:return ((),)
    return tuple(tuple(sorted(L+R+(((i,k),) if k>i+1 else ())+(((k,j),) if j>k+1 else ())))
                 for k in range(i+1,j) for L in triang(i,k) for R in triang(k,j))
def half(T,right):
    D={e:1<<(7*j) for j,e in enumerate(T)}
    def mul(f,g):
        ans={}
        for (k,i),x in f.items():
            for (l,j),y in g.items():
                v=k+l,i+j;ans[v]=ans.get(v,0)+x*y
        return ans
    @cache
    def arc(i,j):
        if (i,j)==(0,7):return {(0,1):1}
        if j==i+1:return {(0,0):1}
        if (i,j) in D:return {(D[i,j],0):1}
        c,d=next((c,d) for c,d in T if i<c<j<d or c<i<d<j)
        w,x,y,z=sorted((c,d,i,j));h=mul(arc(w,x),arc(y,z))
        for k,v in mul(arc(w,z),arc(x,y)).items():h[k]=h.get(k,0)+v
        return {(k-D[c,d],j):v for (k,j),v in h.items()}
    f=[arc(0,i) for i in (1,3,5)];g=[arc(i,7) for i in (1,3,5)]
    return (g+f if right else f+g)+[mul(arc(3,5),arc(5,7)) if right else {(0,0):1}]
TT=sorted(triang(0,7));buf=[]
for right in (False,True):
    buf.append(str(len(TT)))
    for T in TT:
        for f in half(T,right):
            buf.append(str(len(f)));buf.extend(f"{k} {j} {v}" for (k,j),v in f.items())
cs=sorted([(i,j,a,b) for i,j in product(range(2),repeat=2) for a,b in product(range(1,5),repeat=2)
           if a+b>=6 and (i,j,a,b)!=(1,0,4,4)],key=lambda c:(sum(c[2:]),c))
assert cs[15]==(0,1,4,3) and len(cs)==23
args=[(h,*cs[h],5 if h==15 else 0) for h in range(15,23)]
expected=[(64865796910,27936236417),(87714266158,36313143702),(74305415356,29563504906),
          (89962500994,42372304474),(76608066771,34937287307),(143098119435,75576953554),
          (133875878665,69980199439),(155938252245,86965329529)]
with TemporaryDirectory() as td:
    exe=Path(td)/"fiber"
    subprocess.run(["g++","-x","c++","-std=c++17","-O3","-o",str(exe),"-"],input=cpp,text=True,check=True)
    data="\n".join(buf+["267"]+[" ".join(map(str,c)) for c in args])
    p=subprocess.run([exe],input=data,text=True,stdout=subprocess.PIPE)
    print(p.stdout,flush=True)
    assert p.returncode==0
    done=[]
    for line in p.stdout.splitlines():
        t=line.split()
        if t[0]!="DONE":continue
        h=int(t[1]);n=int(t[t.index("rows")+1]);k=int(t[t.index("triples")+1])
        if h==15:n+=27997170087;k+=11918133069
        assert (n,k)==expected[h-15],(h,n,k)
        done.append(h)
    print("Cumulative choices with every full z-row certified in every bridge seed:",73+len(done),"of 81.")
```
