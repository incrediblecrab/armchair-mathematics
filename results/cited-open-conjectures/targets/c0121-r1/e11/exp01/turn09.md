```python
from functools import cache
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from fractions import Fraction
import subprocess, time

cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <unordered_map>
#include <vector>
using namespace std;
using u=uint64_t;using w=__uint128_t;using key=int64_t;
using F=array<u,16>;using V=vector<int>;using St=array<int,3>;
template<class T> struct Hash{size_t operator()(T const&a)const{
    u h=17;for(auto x:a)h=(h^(u)x)*0x9e3779b185ebca87ULL;return h^(h>>32);
}};
struct Meta{int lo,hi,prim;u g;};
vector<F> fs(1);vector<Meta> ms(1);unordered_map<F,int,Hash<F>> ids;
int intern(F const& f){
    auto it=ids.find(f);if(it!=ids.end())return it->second;
    int a=0,b=15;while(a<16&&!f[a])a++;if(a==16)return 0;
    while(!f[b])b--;u g=0;for(int j=a;j<=b;j++)g=gcd(g,f[j]);
    int i=fs.size();fs.push_back(f);ms.push_back({a,b,-1,g});ids.emplace(f,i);return i;
}
int prim(int i){
    int p=ms[i].prim;if(p>=0)return p;
    u g=ms[i].g;p=i;if(g>1){F f=fs[i];for(auto& x:f)x/=g;p=intern(f);}
    ms[i].prim=p;return p;
}
void norm(V& v){
    int h=16;u g=0;for(int i:v)if(i){h=min(h,ms[i].lo);g=gcd(g,ms[i].g);}
    assert(g);if(!h&&g==1)return;
    for(int&i:v)if(i){F f{};for(int j=ms[i].lo;j<=ms[i].hi;j++)f[j-h]=fs[i][j]/g;i=intern(f);}
}
struct Rep{u n;int seed;key k;};
using Pool=unordered_map<V,Rep,Hash<V>>;
void put(Pool&d,V v,Rep r){auto[it,ok]=d.emplace(move(v),r);if(!ok)it->second.n+=r.n;}
using Poly=unordered_map<key,F>;
struct Half{
    array<vector<tuple<key,int,u>>,7> factors;
    unordered_map<int,Poly> memo;
    Poly const& get(array<int,6> p){
        int code=0,j=-1;
        for(int i=0;i<6;i++){
            code=16*code+p[i];
            if(p[i]&&(j<0||factors[i].size()>=factors[j].size()))j=i;
        }
        auto it=memo.find(code);if(it!=memo.end())return it->second;
        Poly ans;
        if(j<0){for(auto[k,h,v]:factors[6])ans[k][h]+=v;}
        else{
            p[j]--;auto const& prev=get(p);
            for(auto[k,h,v]:factors[j])for(auto const&[l,f]:prev){
                auto& a=ans[k+l];
                for(int i=0;i<16;i++)if(f[i]){
                    assert(i+h<16);w x=(w)f[i]*v+a[i+h];assert(x<=UINT64_MAX);a[i+h]=(u)x;
                }
            }
        }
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
Pool halfpool(vector<Half>&HH,St d,vector<St>const&ss,vector<unordered_map<key,int>>&seen,int S){
    Pool out;
    for(int h=0;h<(int)HH.size();h++){
        auto&H=HH[h];unordered_map<key,V> rows;
        for(int i=0;i<(int)ss.size();i++)for(auto const&[k,f]:H.state(d,ss[i])){
            auto[it,ok]=rows.try_emplace(k);if(ok)it->second.resize(ss.size());it->second[i]=intern(f);
        }
        for(auto&[k,v]:rows){
            assert(seen[h].emplace(k,S).second);norm(v);put(out,move(v),{1,h,k});
        }
        H.memo.clear();
    }
    return out;
}
Pool transport(Pool const&C,vector<vector<pair<int,int>>>const&adj,int nt){
    Pool out;
    for(auto const&[v,r]:C){
        vector<F>a(nt);
        for(int i=0;i<(int)v.size();i++)if(v[i])for(auto [j,m]:adj[i])
            for(int k=ms[v[i]].lo;k<=ms[v[i]].hi;k++){
                w x=(w)fs[v[i]][k]*m+a[j][k];assert(x<=UINT64_MAX);a[j][k]=(u)x;
            }
        V f(nt);for(int j=0;j<nt;j++)f[j]=intern(a[j]);norm(f);put(out,move(f),r);
    }
    return out;
}
struct Ent{V v;Rep r;};
struct Scaled{vector<u> v;Rep r;};
struct Family{vector<Scaled> sc;u n=0;};
using Families=unordered_map<V,Family,Hash<V>>;
struct Group{
    vector<Ent> orig;map<u,Families> cached;
    Families const& project(u m){
        auto it=cached.find(m);if(it!=cached.end())return it->second;
        Pool d;
        for(auto const&e:orig){
            V v;for(u b=m;b;b&=b-1)v.push_back(e.v[__builtin_ctzll(b)]);
            norm(v);put(d,move(v),e.r);
        }
        auto& fam=cached[m];
        for(auto const&[v,r]:d){
            V shape;vector<u> scale;
            for(int i:v){shape.push_back(prim(i));scale.push_back(ms[i].g);}
            auto& g=fam[shape];g.n+=r.n;g.sc.push_back({move(scale),r});
        }
        return fam;
    }
};
map<u,Group> groups(Pool const&p){
    map<u,Group> g;
    for(auto const&[v,r]:p){assert(v.size()<=64);u m=0;
        for(int i=0;i<(int)v.size();i++)if(v[i])m|=u(1)<<i;
        g[m].orig.push_back({v,r});
    }
    return g;
}
using Out=array<u,32>;
struct Term{int lo,hi;Out c{};};
unordered_map<u,Term> prods;
Term const* term(int i,int j){
    if(i>j)swap(i,j);u key=((u)i<<32)|j;
    auto it=prods.find(key);if(it!=prods.end())return &it->second;
    Term a={ms[i].lo+ms[j].lo,ms[i].hi+ms[j].hi,{}};
    for(int p=ms[i].lo;p<=ms[i].hi;p++)for(int q=ms[j].lo;q<=ms[j].hi;q++){
        w x=(w)fs[i][p]*fs[j][q]+a.c[p+q];assert(x<=UINT64_MAX);a.c[p+q]=(u)x;
    }
    return &prods.emplace(key,a).first->second;
}
double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
struct Stats{u rows=0,trips=0,shape=0,hard=0,exact=0;};
int threshold;
void join(Families const& L,Families const& R,Stats& st){
    for(auto const&[f,l]:L)for(auto const&[g,r]:R){
        vector<Term const*> a;int lo=32,hi=0;
        for(int j=0;j<(int)f.size();j++){
            auto t=term(f[j],g[j]);a.push_back(t);lo=min(lo,t->lo);hi=max(hi,t->hi);
        }
        u n=l.n*r.n;st.rows+=n;st.trips+=n*max(0,hi-lo-1);st.shape++;
        if(hi-lo<2)continue;
        bool cert=true;
        for(int q=lo+1;q<hi&&cert;q++){
            bool pos=false;for(auto t:a)pos|=t->c[q]!=0;
            if(!pos){cert=false;break;}
            for(int i=0;i<(int)a.size()&&cert;i++)for(int j=0;j<=i;j++){
                auto&x=a[i]->c;auto&y=a[j]->c;
                // The input bounds here also guard the sums of cross-products.
                assert((x[q]|x[q-1]|x[q+1]|y[q]|y[q-1]|y[q+1]) < (u(1)<<60));
                if(2*(w)x[q]*y[q]<(w)threshold*((w)x[q-1]*y[q+1]+(w)x[q+1]*y[q-1])){
                    cert=false;break;
                }
            }
        }
        if(cert)continue;
        st.hard++;
        for(auto const& x:l.sc)for(auto const& y:r.sc){
            Out c{};
            for(int j=0;j<(int)a.size();j++){
                w m=(w)x.v[j]*y.v[j];assert(m<=UINT64_MAX);
                for(int q=a[j]->lo;q<=a[j]->hi;q++){
                    w v=(w)a[j]->c[q]*m+c[q];assert(v<(w(1)<<60));c[q]=(u)v;
                }
            }
            st.exact++;
            for(int q=lo+1;q<hi;q++)if(!c[q]||(w)c[q]*c[q]<(w)threshold*c[q-1]*c[q+1]){
                cout<<"BELOW "<<threshold<<" seed IDs and packed keys "<<x.r.seed<<" "<<x.r.k<<" "<<y.r.seed<<" "<<y.r.k<<" idx "<<q-lo<<" scaled row";
                for(int j=lo;j<=hi;j++)cout<<" "<<c[j];cout<<endl;exit(3);
            }
        }
    }
}
void solve(int ip,int iq,int a,int b,double until){
    vector<Edge>E={{0,0,1},{1,1,1},{2,2,2}};
    if(a)E.push_back({ip,1-ip,a});if(b)E.push_back({1+iq,2-iq,b});
    St dl{},dr{};for(auto[i,j,w]:E){dl[i]+=w;dr[j]+=w;}
    vector<vector<Row>>A(5+a+b);alloc(A,E,0,{},{},1);
    Stats st;double start=now();
    vector<unordered_map<key,int>> seenL(LL.size()),seenR(RR.size());
    for(int S=0;S<(int)A.size();S++){
        vector<St>ss,tt;for(auto r:A[S]){ss.push_back(r.s);tt.push_back(r.t);}
        auto uniq=[](auto&v){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());};
        uniq(ss);uniq(tt);vector<vector<pair<int,int>>>adj(ss.size());
        for(auto[s,t,m]:A[S])adj[lower_bound(ss.begin(),ss.end(),s)-ss.begin()].push_back({int(lower_bound(tt.begin(),tt.end(),t)-tt.begin()),m});
        auto fl=groups(transport(halfpool(LL,dl,ss,seenL,S),adj,tt.size()));
        auto gr=groups(halfpool(RR,dr,tt,seenR,S));
        for(auto&[lm,f]:fl)for(auto&[rm,g]:gr)if(lm&rm){
            if(now()>until){cout<<"TIME "<<ip<<" "<<iq<<" "<<a<<" "<<b<<" S "<<S<<" partial "<<st.rows<<" "<<st.trips<<endl;exit(0);}
            join(f.project(lm&rm),g.project(lm&rm),st);
        }
        prods.clear();
    }
    cout<<"DONE "<<ip<<" "<<iq<<" "<<a<<" "<<b<<" rows "<<st.rows<<" triples "<<st.trips<<" shape/hard/exact "<<st.shape<<" "<<st.hard<<" "<<st.exact<<" sec "<<now()-start<<endl;
    fs.resize(1);ms.resize(1);ids.clear();
}
int main(){
    for(auto*HH:{&LL,&RR}){int n;cin>>n;HH->resize(n);
        for(auto&h:*HH)for(auto&f:h.factors){int z;cin>>z;while(z--){key k;int j;u v;cin>>k>>j>>v;f.emplace_back(k,j,v);}}}
    int limit;cin>>limit>>threshold;double until=now()+limit;
    int i,j,a,b;while(cin>>i>>j>>a>>b)solve(i,j,a,b,until);
}
'''
@cache
def triang(i,j):
    if j<=i+1:return ((),)
    return tuple(tuple(sorted(L+R+(((i,k),) if k>i+1 else ())+(((k,j),) if j>k+1 else ())))
                 for k in range(i+1,j) for L in triang(i,k) for R in triang(k,j))
TT=sorted(triang(0,7))
@cache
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
def inp(TL,TR,cs,limit,threshold):
    buf=[]
    for Tset,right in ((TL,False),(TR,True)):
        buf.append(str(len(Tset)))
        for T in Tset:
            for f in factors(T,right):
                buf.append(str(len(f)))
                buf.extend(f"{k} {j} {v}" for (k,j),v in f.items())
    buf.append(f"{limit} {threshold}");buf.extend(" ".join(map(str,c)) for c in cs)
    return "\n".join(buf)
T1=((0,6),(1,4),(1,6),(2,4),(4,6))
T2=((0,2),(0,3),(0,4),(0,6),(4,6))
T3=((1,4),(1,5),(1,6),(1,7),(2,4))
T4=((0,2),(0,3),(3,6),(3,7),(4,6))
with TemporaryDirectory() as td:
    exe=Path(td)/"fiber"
    subprocess.run(["g++","-x","c++","-std=c++17","-O3","-o",str(exe),"-"],input=cpp,text=True,check=True)
    test=subprocess.check_output([exe],input=inp(TT,TT,[(0,0,1,1)],12,1),text=True)
    print(test,flush=True)
    assert "rows 1336886966 triples 113898259 " in test
    # Degree-eight first in the two pairs achieving the smallest all-seed
    # pure-connector ratios, including their two mixed half-pairings.
    cand=list(product(range(2),range(2),(4,),(4,)))
    print("Hot 2x2 pairs; lower bound being tested is 2. Left/right:",[T1,T3],[T2,T4],flush=True)
    p=subprocess.run([exe],input=inp([T1,T3],[T2,T4],cand,73,2),text=True)
    assert p.returncode in (0,3)
    print("All 132^2 pairs; lower bound being tested is 1:",flush=True)
    cs=[(1,0,2,2),(1,0,3,1),(1,0,4,0),(1,1,1,3),(1,1,2,2),(1,1,3,1)]
    cs+=sorted([(i,j,a,b) for a,b in product(range(1,5),repeat=2) if a+b>=5 for i,j in product(range(2),repeat=2)],key=lambda c:(sum(c[2:]),c))
    subprocess.run([exe],input=inp(TT,TT,cs,181,1),text=True,check=True)
```
