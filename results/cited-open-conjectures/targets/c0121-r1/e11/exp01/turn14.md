```python
from functools import cache
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# Certify whole Cartesian products of half profiles using rational interval
# bounds. No floating-point coefficient comparisons: normalized entries are
# enclosed by floor/ceiling at denominator 4096. Refine any inconclusive
# rectangle, ultimately multiplying the actual coefficient vectors.
cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <memory>
#include <numeric>
#include <unordered_map>
#include <vector>
using namespace std;
using u=uint64_t;using w=__uint128_t;using K=int64_t;
using St=array<int,3>;using F=array<u,16>;using V=vector<int>;
using Clock=chrono::steady_clock;
double now(){return chrono::duration<double>(Clock::now().time_since_epoch()).count();}
double deadline;void checktime(){if(now()>deadline)throw 1;}
template<class T>struct H{size_t operator()(T const&a)const{
    u h=17;for(auto x:a)h=(h^(u)x)*0x9e3779b185ebca87ULL;return h^(h>>32);
}};
struct Rep{u n;int seed;K k;};
template<class T>using Dict=unordered_map<T,Rep,H<T>>;
template<class T>void put(Dict<T>&d,T v,Rep r){
    auto[it,ok]=d.emplace(move(v),r);if(!ok)it->second.n+=r.n;
}
vector<F> fs(1);vector<int> supp(1);vector<u> cont(1);
unordered_map<F,int,H<F>> ids;
int intern(F const& f){
    auto it=ids.find(f);if(it!=ids.end())return it->second;
    int m=0;u g=0;for(int j=0;j<16;j++)if(f[j]){m|=1<<j;g=gcd(g,f[j]);}
    if(!m)return 0;int id=fs.size();fs.push_back(f);supp.push_back(m);cont.push_back(g);ids[f]=id;return id;
}
void norm(V& v){
    int m=0;u g=0;for(int i:v){m|=supp[i];g=gcd(g,cont[i]);}
    assert(g);int h=__builtin_ctz(m);if(!h&&g==1)return;
    for(int&i:v)if(i){F f{};for(int k=h;k<16;k++)f[k-h]=fs[i][k]/g;i=intern(f);}
}
using Poly=unordered_map<K,F>;
struct Half{
    array<vector<tuple<K,int,u>>,7> factors;
    unordered_map<int,Poly> memo;
    Poly const& get(array<int,6> p){
        int code=0,j=-1;
        for(int i=0;i<6;i++){code=16*code+p[i];
            if(p[i]&&(j<0||factors[i].size()>=factors[j].size()))j=i;}
        auto it=memo.find(code);if(it!=memo.end())return it->second;
        Poly ans;
        if(j<0){for(auto[k,h,v]:factors[6])ans[k][h]+=v;}
        else{p[j]--;auto const& prev=get(p);
            for(auto[k,h,v]:factors[j])for(auto const&[l,f]:prev){
                auto& a=ans[k+l];
                for(int i=0;i<16;i++)if(f[i]){
                    assert(i+h<16);w x=(w)f[i]*v+a[i+h];assert(x<=UINT64_MAX);a[i+h]=(u)x;
                }
            }}
        return memo.emplace(code,move(ans)).first->second;
    }
    Poly const& state(St d,St s){return get({s[0],s[1],s[2],d[0]-s[0],d[1]-s[1],d[2]-s[2]});}
};
vector<Half> LL,RR;
struct Row{St s,t;int m;};
using Edge=array<int,3>;
void alloc(vector<vector<Row>>&A,vector<Edge>const&E,int ix,St s,St t,int m){
    if(ix==(int)E.size()){A[s[0]+s[1]+s[2]].push_back({s,t,m});return;}
    auto [i,j,w]=E[ix];int b=1;
    for(int k=0;k<=w;k++){alloc(A,E,ix+1,s,t,m*b);s[i]++;t[j]++;b=b*(w-k)/(k+1);}
}
using Pool=Dict<V>;
Pool pool(vector<Half>&halves,St d,vector<St>const&ss,vector<unordered_map<K,int>>&seen,int S){
    Pool out;
    for(int h=0;h<(int)halves.size();h++){
        auto&H=halves[h];unordered_map<K,V> by;
        for(int i=0;i<(int)ss.size();i++)for(auto const&[k,f]:H.state(d,ss[i])){
            auto[it,ok]=by.try_emplace(k);if(ok)it->second.resize(ss.size());it->second[i]=intern(f);
        }
        for(auto&[k,v]:by){assert(seen[h].emplace(k,S).second);norm(v);put(out,move(v),{1,h,k});}
        H.memo.clear();
    }
    checktime();return out;
}
Pool transport(Pool const&C,vector<vector<pair<int,int>>>const&adj,int nt){
    Pool out;
    for(auto const&[v,r]:C){
        vector<F>a(nt);
        for(int i=0;i<(int)v.size();i++)if(v[i])for(auto[j,m]:adj[i])
            for(unsigned k=supp[v[i]];k;k&=k-1){
                int h=__builtin_ctz(k);w x=(w)fs[v[i]][h]*m+a[j][h];assert(x<=UINT64_MAX);a[j][h]=(u)x;
            }
        V f(nt);for(int j=0;j<nt;j++)f[j]=intern(a[j]);norm(f);put(out,move(f),r);
    }
    return out;
}
constexpr unsigned scale=4096;
using B=uint16_t;
struct Bound{B l,h;};
Bound frac(u a,u m){return {(B)((w)a*scale/m),(B)(((w)a*scale+m-1)/m)};}
struct Entry{vector<u>a;vector<Bound> box;Rep r;};
struct Node{
    int lo,hi,axis;vector<Bound> box;
    unique_ptr<Node> l,r;
};
struct Pack{
    vector<pair<int,int>> pos;
    vector<Entry> es;
    vector<Bound> atoms;
    u count=0;unique_ptr<Node> root;
    unique_ptr<Node> node(int lo,int hi){
        auto n=make_unique<Node>();n->lo=lo;n->hi=hi;n->box=es[lo].box;
        for(int i=lo+1;i<hi;i++)for(size_t j=0;j<pos.size();j++){
            n->box[j].l=min(n->box[j].l,es[i].box[j].l);n->box[j].h=max(n->box[j].h,es[i].box[j].h);
        }
        n->axis=0;for(int j=1;j<(int)pos.size();j++)
            if(n->box[j].h-n->box[j].l>n->box[n->axis].h-n->box[n->axis].l)n->axis=j;
        return n;
    }
    void split(Node&n){
        if(n.l)return;int mid=(n.lo+n.hi)/2,j=n.axis;
        nth_element(es.begin()+n.lo,es.begin()+mid,es.begin()+n.hi,[&](Entry const&a,Entry const&b){return a.box[j].l<b.box[j].l;});
        n.l=node(n.lo,mid);n.r=node(mid,n.hi);
    }
};
struct Group{
    V shape;u mask=0,count=0;vector<pair<V,Rep>> raw;
    map<u,Pack> cache;
    Pack& get(u mask){
        auto[it,ok]=cache.try_emplace(mask);Pack&p=it->second;if(!ok)return p;
        for(u m=mask;m;m&=m-1){
            int t=__builtin_ctzll(m);for(unsigned b=shape[t];b;b&=b-1)p.pos.push_back({t,__builtin_ctz(b)});
        }
        p.atoms.assign(p.pos.size(),{scale,0});Dict<vector<u>> d;
        for(auto const&[v,r]:raw){
            vector<u>a;u g=0;for(auto[t,q]:p.pos){u x=fs[v[t]][q];a.push_back(x);g=gcd(g,x);}
            if(g>1)for(u&x:a)x/=g;put(d,move(a),r);
        }
        for(auto const&[a,r]:d){
            u mx=*max_element(a.begin(),a.end());Entry e{a,{},r};e.box.reserve(a.size());
            u mt[64]={};for(size_t j=0;j<a.size();j++){int t=p.pos[j].first;mt[t]=max(mt[t],a[j]);}
            for(size_t j=0;j<a.size();j++){
                e.box.push_back(frac(a[j],mx));auto b=frac(a[j],mt[p.pos[j].first]);
                p.atoms[j].l=min(p.atoms[j].l,b.l);p.atoms[j].h=max(p.atoms[j].h,b.h);
            }
            p.count+=r.n;p.es.push_back(move(e));
        }
        p.root=p.node(0,p.es.size());return p;
    }
};
map<V,Group> groups(Pool const&d){
    map<V,Group> out;
    for(auto const&[v,r]:d){V sh;u mask=0;assert(v.size()<=64);
        for(int j=0;j<(int)v.size();j++){sh.push_back(supp[v[j]]);if(v[j])mask|=u(1)<<j;}
        auto&g=out[sh];if(g.shape.empty()){g.shape=sh;g.mask=mask;}g.count+=r.n;g.raw.push_back({v,r});}
    return out;
}
struct Op{int i,j,q,t;};
using C=array<u,32>;
struct Stats{u rows=0,trips=0,atoms=0,boxes=0,exact=0;};
void test(Pack&L,Pack&R,Node&x,Node&y,vector<Op>const&ops,unsigned todo,Stats&st){
    if((++st.boxes&32767)==0)checktime();
    C lo{},hi{};
    for(auto[i,j,q,t]:ops){lo[q]+=(u)x.box[i].l*y.box[j].l;hi[q]+=(u)x.box[i].h*y.box[j].h;}
    for(unsigned b=todo;b;b&=b-1){int q=__builtin_ctz(b);if((w)lo[q]*lo[q]>=(w)hi[q-1]*hi[q+1])todo&=~(1u<<q);}
    if(!todo)return;
    int nx=x.hi-x.lo,ny=y.hi-y.lo;
    if((u)nx*ny<=32){
        for(int i=x.lo;i<x.hi;i++)for(int j=y.lo;j<y.hi;j++){
            auto&a=L.es[i];auto&b=R.es[j];C c{};
            for(auto[h,k,q,t]:ops){w z=(w)a.a[h]*b.a[k]+c[q];assert(z<=UINT64_MAX);c[q]=(u)z;}
            st.exact++;
            for(unsigned m=todo;m;m&=m-1){int q=__builtin_ctz(m);
                if((w)c[q]*c[q]<(w)c[q-1]*c[q+1]){
                    cout<<"BAD half IDs/keys "<<a.r.seed<<" "<<a.r.k<<" "<<b.r.seed<<" "<<b.r.k<<" normalized midpoint index "<<q<<" normalized row";
                    for(auto v:c)cout<<" "<<v;cout<<endl;exit(3);}
            }
        }
        return;
    }
    if(nx>=ny){L.split(x);test(L,R,*x.l,y,ops,todo,st);test(L,R,*x.r,y,ops,todo,st);}
    else{R.split(y);test(L,R,x,*y.l,ops,todo,st);test(L,R,x,*y.r,ops,todo,st);}
}
void join(Group&f,Group&g,Stats&st){
    u mask=f.mask&g.mask;if(!mask)return;
    unsigned s=0;for(u m=mask;m;m&=m-1){int t=__builtin_ctzll(m);
        for(unsigned b=f.shape[t];b;b&=b-1)s|=(unsigned)g.shape[t]<<__builtin_ctz(b);}
    int lo=__builtin_ctz(s),hi=31-__builtin_clz(s);
    assert((s>>lo)==((1u<<(hi-lo+1))-1));u cnt=f.count*g.count;
    st.rows+=cnt;st.trips+=cnt*max(0,hi-lo-1);if(hi-lo<2)return;
    auto&L=f.get(mask);auto&R=g.get(mask);vector<Op> ops;
    C al[64]{},ah[64]{};vector<int> ts;
    for(u b=mask;b;b&=b-1)ts.push_back(__builtin_ctzll(b));
    for(int i=0;i<(int)L.pos.size();i++)for(int j=0;j<(int)R.pos.size();j++)if(L.pos[i].first==R.pos[j].first){
        int t=L.pos[i].first,q=L.pos[i].second+R.pos[j].second;ops.push_back({i,j,q,t});
        al[t][q]+=(u)L.atoms[i].l*R.atoms[j].l;ah[t][q]+=(u)L.atoms[i].h*R.atoms[j].h;
    }
    unsigned todo=0;
    for(int q=lo+1;q<hi;q++){
        bool good=true;
        for(int t:ts){for(int r:ts)if(r<=t&&2*(w)al[t][q]*al[r][q]<(w)ah[t][q-1]*ah[r][q+1]+(w)ah[t][q+1]*ah[r][q-1]){good=false;break;}if(!good)break;}
        if(!good)todo|=1u<<q;
    }
    if(todo)test(L,R,*L.root,*R.root,ops,todo,st);else st.atoms+=cnt;
}
void solve(int i,int j,int a,int b){
    vector<Edge>E={{0,0,1},{1,1,1},{2,2,2}};if(a)E.push_back({i,1-i,a});if(b)E.push_back({1+j,2-j,b});
    St dl{},dr{};for(auto[l,r,w]:E){dl[l]+=w;dr[r]+=w;}
    vector<vector<Row>>A(5+a+b);alloc(A,E,0,{},{},1);Stats st;
    vector<unordered_map<K,int>> seenL(LL.size()),seenR(RR.size());double start=now();
    for(int S=0;S<(int)A.size();S++){
        vector<St>ss,ts;for(auto x:A[S]){ss.push_back(x.s);ts.push_back(x.t);}
        auto uniq=[](auto&v){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());};
        uniq(ss);uniq(ts);vector<vector<pair<int,int>>>adj(ss.size());
        for(auto[s,t,m]:A[S])adj[lower_bound(ss.begin(),ss.end(),s)-ss.begin()].push_back({int(lower_bound(ts.begin(),ts.end(),t)-ts.begin()),m});
        auto fl=groups(transport(pool(LL,dl,ss,seenL,S),adj,ts.size()));auto gr=groups(pool(RR,dr,ts,seenR,S));
        for(auto&[x,f]:fl)for(auto&[y,g]:gr){checktime();join(f,g,st);}
        fs.resize(1);supp.resize(1);cont.resize(1);ids.clear();
        if(a+b==8)cout<<" S "<<S<<" rows "<<st.rows<<" boxes "<<st.boxes<<" exact "<<st.exact<<" sec "<<now()-start<<endl;
    }
    cout<<"DONE "<<i<<" "<<j<<" "<<a<<" "<<b<<" rows "<<st.rows<<" triples "<<st.trips<<" atom-covered rows "<<st.atoms<<" boxes "<<st.boxes<<" exact "<<st.exact<<" seconds "<<now()-start<<endl;
}
int main(){
    for(auto hh:{&LL,&RR}){int n;cin>>n;hh->resize(n);
        for(auto&h:*hh)for(auto&f:h.factors){int z;cin>>z;while(z--){K k;int j;u v;cin>>k>>j>>v;f.emplace_back(k,j,v);}}}
    int limit;cin>>limit;deadline=now()+limit;int i,j,a,b;
    while(cin>>i>>j>>a>>b){try{solve(i,j,a,b);}catch(int){cout<<"INCOMPLETE "<<i<<" "<<j<<" "<<a<<" "<<b<<endl;break;}}
}
'''
@cache
def triang(i,j):
    if j<=i+1:return ((),)
    return tuple(tuple(sorted(L+R+(((i,k),) if k>i+1 else ())+(((k,j),) if j>k+1 else ())))
                 for k in range(i+1,j) for L in triang(i,k) for R in triang(k,j))
TT=sorted(triang(0,7))
def half(T,right):
    D={e:1<<(7*j) for j,e in enumerate(T)}
    def mul(f,g):
        h={}
        for (k,i),x in f.items():
            for (l,j),y in g.items():
                v=k+l,i+j;h[v]=h.get(v,0)+x*y
        return h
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
buf=[]
for right in (False,True):
    buf.append("132")
    for T in TT:
        for f in half(T,right):
            buf.append(str(len(f)));buf.extend(f"{k} {j} {v}" for (k,j),v in f.items())
cases=[(0,0,1,1),(1,1,1,3),(1,1,2,2),(1,1,3,1)]
# Then go directly to the mixed-power case with the tightest known ratio.
cases += [(1,0,4,4)]
cases += sorted([(i,j,a,b) for a,b in product(range(1,5),repeat=2) if a+b>=5
                 for i,j in product(range(2),repeat=2) if (i,j,a,b)!=(1,0,4,4)],
                key=lambda c:(sum(c[2:]),c))
with TemporaryDirectory() as td:
    exe=Path(td)/"boxes"
    subprocess.run(["g++","-x","c++","-std=c++17","-O3","-o",str(exe),"-"],input=cpp,text=True,check=True)
    data="\n".join(buf+["258"]+[" ".join(map(str,c)) for c in cases])
    p=subprocess.run([exe],input=data,text=True,stdout=subprocess.PIPE)
    print(p.stdout,flush=True)
    assert p.returncode==0
    done=[line.split() for line in p.stdout.splitlines() if line.startswith("DONE")]
    assert done[0][6:9]==["1336886966","triples","113898259"]
    print("Cumulative full-coefficient all-seed coverage:",
          37+len(done),"of 81 choices;",
          166562473791+sum(int(x[6]) for x in done[1:]),"rows;",
          28677698339+sum(int(x[8]) for x in done[1:]),"interior inequalities.")
```
