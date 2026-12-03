```python
from functools import cache
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, time

# Native exhaustive join. For a pair of support masks, project both half
# profiles to their intersection BEFORE normalization. Coordinates discarded
# here multiply zero. Count represented rows, not just distinct profiles.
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
#include <boost/multiprecision/cpp_int.hpp>
using namespace std;
using u=uint64_t; using i64=int64_t; using w=__uint128_t;
using boost::multiprecision::uint256_t;
using F=array<u,16>; using V=vector<int>;
using Clock=chrono::steady_clock;
template<class T>struct H{size_t operator()(T const&v)const{
    u h=17;for(auto x:v)h=(h^(u)x)*0x9e3779b185ebca87ULL;return h^(h>>31);
}};
struct Info{int lo,hi;u g,mass;};
vector<F> fs(1);vector<Info> info(1);unordered_map<F,int,H<F>> ids;
int id(F const& f){
    auto it=ids.find(f);if(it!=ids.end())return it->second;
    int a=0,b=15;while(a<16&&!f[a])++a;if(a==16)return 0;
    while(!f[b])--b;u g=0;w m=0;
    for(int j=a;j<=b;j++){g=gcd(g,f[j]);m+=f[j];}
    assert(m<=UINT64_MAX);int k=fs.size();fs.push_back(f);
    info.push_back({a,b,g,(u)m});ids.emplace(f,k);return k;
}
void norm(V& v){
    int h=16;u g=0;
    for(int i:v)if(i){h=min(h,info[i].lo);g=gcd(g,info[i].g);}
    assert(g);if(!h&&g==1)return;
    for(int&i:v)if(i){F f{};for(int j=info[i].lo;j<=info[i].hi;j++)f[j-h]=fs[i][j]/g;i=id(f);}
}
struct Rep{u n;int seed;i64 k;};
using Pool=unordered_map<V,Rep,H<V>>;
void put(Pool& D,V v,Rep r){
    auto [it,ok]=D.emplace(move(v),r);if(!ok)it->second.n+=r.n;
}
struct Factor{vector<tuple<i64,int,u>> terms;};
using Poly=unordered_map<i64,F>;
using SP=shared_ptr<Poly>;
struct Half{
    array<Factor,7> factors;
    unordered_map<int,SP> memo;
    SP get(array<int,6> p){
        int key=0,ix=-1;
        for(int i=0;i<6;i++){
            key=key*16+p[i];
            if(p[i]&&(ix<0||factors[i].terms.size()>=factors[ix].terms.size()))ix=i;
        }
        auto it=memo.find(key);if(it!=memo.end())return it->second;
        SP ans=make_shared<Poly>();
        if(ix<0){for(auto [k,j,v]:factors[6].terms)(*ans)[k][j]+=v;}
        else{
            p[ix]--;SP pp=get(p);
            for(auto [l,j,v]:factors[ix].terms)
                for(auto const& [k,f]:*pp){
                    F& a=(*ans)[k+l];
                    for(int i=0;i<16-j;i++)if(f[i]){
                        w x=(w)f[i]*v+a[i+j];assert(x<=UINT64_MAX);a[i+j]=(u)x;
                    }
                    for(int i=16-j;i<16;i++)assert(!f[i]);
                }
        }
        memo[key]=ans;return ans;
    }
};
using St=array<int,3>;
struct Row{St s,t;int m;};
using Edge=array<int,3>;
int choose(int n,int k){int x=1;for(int i=1;i<=k;i++)x=x*(n-i+1)/i;return x;}
void alloc(vector<vector<Row>>&A,vector<Edge>const&E,int ix,St s,St t,int m){
    if(ix==(int)E.size()){A[s[0]+s[1]+s[2]].push_back({s,t,m});return;}
    auto [i,j,w]=E[ix];
    for(int k=0;k<=w;k++){alloc(A,E,ix+1,s,t,m*choose(w,k));s[i]++;t[j]++;}
}
Pool halfpool(vector<Half>&HH,St d,vector<St> const&ss,vector<unordered_map<i64,int>>&seen,int S){
    Pool out;
    for(int h=0;h<(int)HH.size();h++){
        auto& H=HH[h];unordered_map<i64,V> rows;
        for(int i=0;i<(int)ss.size();i++){
            auto s=ss[i];array<int,6> p={s[0],s[1],s[2],d[0]-s[0],d[1]-s[1],d[2]-s[2]};
            auto pp=H.get(p);
            for(auto const&[k,f]:*pp){
                auto [it,ok]=rows.try_emplace(k);
                if(ok)it->second.resize(ss.size());it->second[i]=id(f);
            }
        }
        for(auto&[k,v]:rows){
            assert(seen[h].emplace(k,S).second);
            norm(v);put(out,move(v),{1,h,k});
        }
        H.memo.clear();
    }
    return out;
}
Pool transport(Pool const&C,vector<vector<pair<int,int>>>const&adj,int nt){
    Pool out;
    for(auto const&[v,r]:C){
        vector<F> a(nt);
        for(int i=0;i<(int)v.size();i++)if(v[i])for(auto [j,m]:adj[i])
            for(int k=info[v[i]].lo;k<=info[v[i]].hi;k++){
                w x=(w)fs[v[i]][k]*m+a[j][k];assert(x<=UINT64_MAX);a[j][k]=(u)x;
            }
        V f(nt);for(int j=0;j<nt;j++)f[j]=id(a[j]);norm(f);put(out,move(f),r);
    }
    return out;
}
struct Ent{V v;Rep r;};
struct Group{
    vector<Ent> orig;
    map<u,vector<Ent>> pr;
    vector<Ent>const& project(u m){
        auto it=pr.find(m);if(it!=pr.end())return it->second;
        Pool d;
        for(auto const&e:orig){
            V v;for(u b=m;b;b&=b-1)v.push_back(e.v[__builtin_ctzll(b)]);
            norm(v);put(d,move(v),e.r);
        }
        auto& a=pr[m];a.reserve(d.size());
        for(auto const&[v,r]:d)a.push_back({v,r});return a;
    }
};
map<u,Group> groups(Pool const& p){
    map<u,Group> g;
    for(auto const& [v,r]:p){
        assert(v.size()<=64);u m=0;
        for(int i=0;i<(int)v.size();i++)if(v[i])m|=u(1)<<i;
        g[m].orig.push_back({v,r});
    }
    return g;
}
struct Parts{u n=0,ni=0,calls=0;};
using Out=array<u,32>;
using Int=uint256_t;
bool smaller(w a,w b,w c,w d){
    if(((a|b|c|d)>>64)==0)return a*d<c*b;
    return Int(a)*Int(d)<Int(c)*Int(b);
}
struct Result{Parts ct;w num=0,den=0;Rep l{},r{};int idx=-1;};
using Pair=pair<int,int>;
struct PH{size_t operator()(Pair const&k)const{return (u(k.first)<<32)^k.second;}};
struct Term{int lo,hi;Out c{};};
unordered_map<Pair,Term,PH> prods;
Term const& term(int i,int j){
    if(i>j)swap(i,j);Pair key={i,j};
    auto it=prods.find(key);if(it!=prods.end())return it->second;
    Term a={info[i].lo+info[j].lo,info[i].hi+info[j].hi,{}};
    for(int p=info[i].lo;p<=info[i].hi;p++)for(int q=info[j].lo;q<=info[j].hi;q++){
        w x=(w)fs[i][p]*fs[j][q]+a.c[p+q];assert(x<=UINT64_MAX);a.c[p+q]=(u)x;
    }
    return prods.emplace(key,a).first->second;
}
void join(vector<Ent>const&L,vector<Ent>const&R,Result& res){
    // Work in batches: for a fixed entry on the smaller side cache the
    // univariate products at every used component ID on the opposite side.
    if(L.empty()||R.empty())return;
    if(L.size()>R.size()){
        Result t;join(R,L,t);
        res.ct.n+=t.ct.n;res.ct.ni+=t.ct.ni;res.ct.calls+=t.ct.calls;
        if(t.den&&(!res.den||smaller(t.num,t.den,res.num,res.den))){
            res.num=t.num;res.den=t.den;res.l=t.r;res.r=t.l;res.idx=t.idx;
        }
        return;
    }
    int dim=L[0].v.size();
    vector<map<int,int>> col(dim);
    vector<int> rr;rr.reserve(R.size()*dim);
    for(auto const&e:R)for(int j=0;j<dim;j++){
        auto [it,ok]=col[j].emplace(e.v[j],col[j].size());rr.push_back(it->second);
    }
    vector<vector<Term const*>> sel(dim);
    for(int j=0;j<dim;j++)sel[j].resize(col[j].size());
    for(auto const&l:L){
        for(int j=0;j<dim;j++)for(auto [v,k]:col[j])sel[j][k]=&term(l.v[j],v);
        size_t pos=0;
        for(auto const&r:R){
            Out c{};int lo=32,hi=0;
            for(int j=0;j<dim;j++){
                auto const&t=*sel[j][rr[pos++]];
                lo=min(lo,t.lo);hi=max(hi,t.hi);
                for(int q=t.lo;q<=t.hi;q++){u old=c[q];c[q]+=t.c[q];assert(c[q]>=old);}
            }
            u mult=l.r.n*r.r.n;res.ct.n+=mult;res.ct.ni+=mult*max(0,hi-lo-1);res.ct.calls++;
            for(int q=lo+1;q<hi;q++){
                w a=(w)c[q]*c[q],b=(w)c[q-1]*c[q+1];
                if(!c[q]||a<b){
                    cout<<"BAD half IDs/keys "<<l.r.seed<<" "<<l.r.k<<" "<<r.r.seed<<" "<<r.r.k<<" offset "<<q-lo<<" row";
                    for(int k=lo;k<=hi;k++)cout<<" "<<c[k];cout<<endl;exit(2);
                }
                if(!res.den||smaller(a,b,res.num,res.den)){
                    res.num=a;res.den=b;res.idx=q-lo;res.l=l.r;res.r=r.r;
                }
            }
        }
    }
}
vector<Half> LL,RR;
void solve(int ip,int iq,int a,int b,double until){
    vector<Edge>E={{0,0,1},{1,1,1},{2,2,2}};
    if(a)E.push_back({ip,1-ip,a});if(b)E.push_back({1+iq,2-iq,b});
    St dl{},dr{};for(auto[i,j,w]:E){dl[i]+=w;dr[j]+=w;}
    vector<vector<Row>>A(5+a+b);alloc(A,E,0,{},{},1);
    Result res;
    vector<unordered_map<i64,int>> seenL(LL.size()),seenR(RR.size());
    auto now=[](){return chrono::duration<double>(Clock::now().time_since_epoch()).count();};
    double start=now();
    for(int S=0;S<(int)A.size();S++){
        vector<St> ss,tt;for(auto r:A[S]){ss.push_back(r.s);tt.push_back(r.t);}
        auto uniq=[](auto& v){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());};
        uniq(ss);uniq(tt);
        vector<vector<Pair>> adj(ss.size());
        for(auto [s,t,m]:A[S])adj[lower_bound(ss.begin(),ss.end(),s)-ss.begin()].push_back({int(lower_bound(tt.begin(),tt.end(),t)-tt.begin()),m});
        auto fl=groups(transport(halfpool(LL,dl,ss,seenL,S),adj,tt.size()));
        auto gr=groups(halfpool(RR,dr,tt,seenR,S));
        for(auto&[lm,f]:fl)for(auto&[rm,g]:gr)if(lm&rm){
            if(now()>until){cout<<"TIME "<<S<<" "<<res.ct.n<<" "<<res.ct.ni<<endl;exit(0);}
            auto const&x=f.project(lm&rm);auto const&y=g.project(lm&rm);join(x,y,res);
        }
        prods.clear();
        if(a+b>=6)cout<<" S "<<S<<" masks "<<fl.size()<<" "<<gr.size()<<" raw joins "<<res.ct.calls<<" seconds "<<now()-start<<endl;
    }
    cout<<"DONE "<<ip<<" "<<iq<<" "<<a<<" "<<b<<" rows "<<res.ct.n<<" triples "<<res.ct.ni<<" evaluations "<<res.ct.calls;
    if(res.den){
        auto extract=[](Half& H,St d,St s,i64 k){
            array<int,6> p={s[0],s[1],s[2],d[0]-s[0],d[1]-s[1],d[2]-s[2]};
            SP f=H.get(p);auto it=f->find(k);return it==f->end()?0:id(it->second);
        };
        array<Int,32> c{};
        for(auto const& aa:A)for(auto[s,t,m]:aa){
            int i=extract(LL[res.l.seed],dl,s,res.l.k),j=extract(RR[res.r.seed],dr,t,res.r.k);
            if(i&&j)for(int h=info[i].lo;h<=info[i].hi;h++)for(int k=info[j].lo;k<=info[j].hi;k++)c[h+k]+=Int(m)*fs[i][h]*fs[j][k];
        }
        int lo=0,hi=31;while(!c[lo])lo++;while(!c[hi])hi--;int q=lo+res.idx;
        assert(c[q]*c[q]*Int(res.den)==c[q-1]*c[q+1]*Int(res.num));
        cout<<" witness "<<res.l.seed<<" "<<res.l.k<<" "<<res.r.seed<<" "<<res.r.k<<" start "<<lo-4-a-b<<" idx "<<res.idx<<" row";
        for(int i=lo;i<=hi;i++)cout<<" "<<c[i];
    }
    cout<<" seconds "<<now()-start<<endl;
    for(auto*HH:{&LL,&RR})for(auto&H:*HH)H.memo.clear();
    fs.resize(1);info.resize(1);ids.clear();prods.clear();
}
int main(){
    for(auto*HH:{&LL,&RR}){int n;cin>>n;HH->resize(n);
        for(auto&h:*HH)for(auto&f:h.factors){int z;cin>>z;while(z--){i64 k;int j;u v;cin>>k>>j>>v;f.terms.emplace_back(k,j,v);}}}
    int limit;cin>>limit;double until=chrono::duration<double>(Clock::now().time_since_epoch()).count()+limit;
    int ip,iq,a,b;while(cin>>ip>>iq>>a>>b)solve(ip,iq,a,b,until);
}
'''
@cache
def triang(i,j):
    if j<=i+1:return ((),)
    return tuple(tuple(sorted(L+R+(((i,k),) if k>i+1 else ())+(((k,j),) if j>k+1 else ())))
                 for k in range(i+1,j) for L in triang(i,k) for R in triang(k,j))
TT=sorted(triang(0,7)); assert len(TT)==132
def factors(T,right):
    D={e:1<<(7*i) for i,e in enumerate(T)}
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
    A=[arc(0,i) for i in (1,3,5)];B=[arc(i,7) for i in (1,3,5)]
    return ((B+A) if right else (A+B))+[mul(arc(3,5),arc(5,7)) if right else {(0,0):1}]
def inp(TL,TR,cs,limit):
    buf=[]
    for Tset,right in ((TL,False),(TR,True)):
        buf.append(str(len(Tset)))
        for T in Tset:
            for f in factors(T,right):
                buf.append(str(len(f)))
                buf.extend(f"{k} {j} {v}" for (k,j),v in f.items())
    buf.append(str(limit));buf.extend(" ".join(map(str,c)) for c in cs)
    return "\n".join(buf)
with TemporaryDirectory() as td:
    exe=Path(td)/"fiber"
    subprocess.run(["g++","-x","c++","-std=c++17","-O3","-o",str(exe),"-"],input=cpp,text=True,check=True)
    test=subprocess.check_output([exe],input=inp(TT,TT,[(0,0,1,1)],12),text=True)
    print(test,flush=True)
    assert "rows 1336886966 triples 113898259 " in test
    cs=[(1,0,2,2),(1,0,3,1),(1,0,4,0),(1,1,1,3),(1,1,2,2),(1,1,3,1)]
    cs+=sorted([(i,j,a,b) for a,b in product(range(1,5),repeat=2) if a+b>=5 for i,j in product(range(2),repeat=2)],
               key=lambda c:(sum(c[2:]),c))
    subprocess.run([exe],input=inp(TT,TT,cs,249),text=True,check=True)
```
