```python
from functools import cache
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# Scan the high-power seed pairs for support gaps without enumerating
# coefficient magnitudes. The Boolean image of a positive Laurent polynomial
# gives its EXACT support. Test 64 right profiles at once, keeping their
# multiplicities for the nonempty-row and interior-position counts.
cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using u=uint64_t;using K=int64_t;using M=uint16_t;
using St=array<int,3>;using V=vector<M>;
double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
struct Hash{size_t operator()(V const& v)const{
    u h=17;for(M x:v)h=(h^(u)x)*0x9e3779b185ebca87ULL;return h^(h>>31);
}};
struct Rep{u n;int seed;K k;};
using Pool=unordered_map<V,Rep,Hash>;
void put(Pool&d,V v,Rep r){
    unsigned z=0;for(auto x:v)z|=x;assert(z);int h=__builtin_ctz(z);
    if(h)for(M&x:v)x>>=h;
    auto[it,ok]=d.emplace(move(v),r);if(!ok)it->second.n+=r.n;
}
using Poly=unordered_map<K,M>;
struct Half{
    array<vector<pair<K,int>>,7> factors;
    unordered_map<int,Poly> memo;
    Poly const& get(array<int,6> p){
        int code=0,j=-1;
        for(int i=0;i<6;i++){
            code=16*code+p[i];
            if(p[i]&&(j<0||factors[i].size()>=factors[j].size()))j=i;
        }
        auto it=memo.find(code);if(it!=memo.end())return it->second;
        Poly ans;
        if(j<0){for(auto[k,h]:factors[6])ans[k]|=1u<<h;}
        else{
            p[j]--;auto const& prev=get(p);
            for(auto[k,h]:factors[j])for(auto const&[l,f]:prev){
                unsigned z=unsigned(f)<<h;assert(z<=65535);ans[k+l]|=z;
            }
        }
        return memo.emplace(code,move(ans)).first->second;
    }
    Poly const& state(St d,St s){return get({s[0],s[1],s[2],d[0]-s[0],d[1]-s[1],d[2]-s[2]});}
};
vector<Half> LL,RR;
using Edge=array<int,3>;using Pair=pair<int,int>;
struct Alloc{St s,t;};
void allocations(vector<vector<Alloc>>&A,vector<Edge>const&E,int ix,St s,St t){
    if(ix==(int)E.size()){A[s[0]+s[1]+s[2]].push_back({s,t});return;}
    auto [i,j,w]=E[ix];
    for(int k=0;k<=w;k++){allocations(A,E,ix+1,s,t);s[i]++;t[j]++;}
}
vector<Pool> pool(vector<Half>&HH,St d,vector<vector<St>>const&states){
    vector<Pool> out(states.size());
    for(int h=0;h<(int)HH.size();h++){
        auto&H=HH[h];unordered_map<K,int> seen;
        for(int S=0;S<(int)states.size();S++){
            auto const&ss=states[S];unordered_map<K,V> rows;
            for(int i=0;i<(int)ss.size();i++)for(auto const&[k,f]:H.state(d,ss[i])){
                auto[it,ok]=rows.try_emplace(k);if(ok)it->second.resize(ss.size());it->second[i]=f;
            }
            for(auto&[k,v]:rows){assert(seen.emplace(k,S).second);put(out[S],move(v),{1,h,k});}
            if(H.memo.size()>256)H.memo.clear();
        }
        H.memo.clear();
    }
    return out;
}
Pool transport(Pool const&C,int t,vector<Pair>const&adj){
    Pool out;
    for(auto const&[v,r]:C){V w(t);for(auto[i,j]:adj)w[j]|=v[i];put(out,move(w),r);}
    return out;
}
struct Query{array<int,16> ids{};int deg;Rep r;};
struct Stats{u rows=0,trips=0,comparisons=0;};
void scan(Pool const&F,Pool const&G,int dim,Stats& st,double stop){
    assert(dim<=64);
    vector<Query> queries;vector<u> masks;unordered_map<u,int> ids;
    int maxl=0;
    for(auto const&[v,r]:F){
        u a[16]={};
        for(int j=0;j<dim;j++)for(unsigned x=v[j];x;x&=x-1)a[__builtin_ctz(x)]|=u(1)<<j;
        Query q{};q.r=r;q.deg=0;
        for(int k=0;k<16;k++){
            auto[it,ok]=ids.emplace(a[k],masks.size());if(ok)masks.push_back(a[k]);
            q.ids[k]=it->second;if(a[k])q.deg=k;
        }
        maxl=max(maxl,q.deg);queries.push_back(q);
    }
    vector<pair<V const*,Rep>> gs;
    for(auto const&[v,r]:G)gs.emplace_back(&v,r);
    for(int off=0;off<(int)gs.size();off+=64){
        if(now()>stop)throw 1;
        int n=min(64,int(gs.size())-off),maxr=0;
        array<array<u,16>,64> tab{};
        array<array<u,256>,8> weight{};
        for(int i=0;i<n;i++){
            auto const&v=*gs[off+i].first;
            weight[i/8][1u<<(i%8)]=gs[off+i].second.n;
            for(int j=0;j<dim;j++)for(unsigned x=v[j];x;x&=x-1){
                int k=__builtin_ctz(x);maxr=max(maxr,k);tab[j][k]|=u(1)<<i;
            }
        }
        for(auto&b:weight)for(int j=1;j<256;j++)if(j&(j-1))b[j]=b[j&(j-1)]+b[j&-j];
        auto count=[&](u set){
            u z=0;for(int i=0;set;i++,set>>=8)z+=weight[i][set&255];return z;
        };
        vector<array<u,16>> look(masks.size());
        for(int i=0;i<(int)masks.size();i++)for(u m=masks[i];m;m&=m-1){
            auto&v=tab[__builtin_ctzll(m)];for(int j=0;j<=maxr;j++)look[i][j]|=v[j];
        }
        for(auto const&q:queries){
            u coeff[32]={},seen=0,gap=0;
            for(int i=0;i<=q.deg;i++){
                auto const&v=look[q.ids[i]];
                for(int j=0;j<=maxr;j++)coeff[i+j]|=v[j];
            }
            u triples=0;
            for(int j=0;j<=q.deg+maxr;j++){
                u b=coeff[j];if(gap&b){
                    auto&r=gs[off+__builtin_ctzll(gap&b)].second;
                    cout<<"HOLE in actual row: left seed/key "<<q.r.seed<<" "<<q.r.k
                        <<" right seed/key "<<r.seed<<" "<<r.k<<" degree after gap "<<j<<endl;exit(4);
                }
                gap|=seen&~b;seen|=b;
                if(j>=2)triples+=count(b&coeff[j-1]&coeff[j-2]);
            }
            st.rows+=count(seen)*q.r.n;st.trips+=triples*q.r.n;st.comparisons+=n;
        }
    }
}
void solve(int i,int j,int a,int b,double stop){
    vector<Edge>E={{0,0,1},{1,1,1},{2,2,2}};
    if(a)E.push_back({i,1-i,a});if(b)E.push_back({1+j,2-j,b});
    St dl{},dr{};for(auto[l,r,w]:E){dl[l]+=w;dr[r]+=w;}
    vector<vector<Alloc>>A(5+a+b);allocations(A,E,0,{},{});
    vector<vector<St>>ss(A.size()),ts(A.size());vector<vector<Pair>>adj(A.size());
    for(int S=0;S<(int)A.size();S++){
        for(auto [s,t]:A[S]){ss[S].push_back(s);ts[S].push_back(t);}
        auto uniq=[](auto&v){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());};
        uniq(ss[S]);uniq(ts[S]);
        for(auto[s,t]:A[S])adj[S].emplace_back(lower_bound(ss[S].begin(),ss[S].end(),s)-ss[S].begin(),lower_bound(ts[S].begin(),ts[S].end(),t)-ts[S].begin());
    }
    double t0=now();
    auto F=pool(LL,dl,ss),G=pool(RR,dr,ts);Stats st;
    for(int S=0;S<(int)A.size();S++){
        auto f=transport(F[S],ts[S].size(),adj[S]);auto const&g=G[S];
        try{
            if(f.size()<g.size())scan(g,f,ts[S].size(),st,stop);
            else scan(f,g,ts[S].size(),st,stop);
        }catch(int){cout<<"TIME "<<i<<" "<<j<<" "<<a<<" "<<b<<" S "<<S<<endl;exit(0);}
    }
    cout<<"DONE "<<i<<" "<<j<<" "<<a<<" "<<b<<" "<<st.rows<<" "<<st.trips<<" "<<st.comparisons<<" "<<now()-t0<<endl;
}
int main(){
    for(auto H:{&LL,&RR}){int n;cin>>n;H->resize(n);
        for(auto&h:*H)for(auto&f:h.factors){int z;cin>>z;while(z--){K k;int j;cin>>k>>j;f.emplace_back(k,j);}}}
    int limit;cin>>limit;double stop=now()+limit;int i,j,a,b;while(cin>>i>>j>>a>>b)solve(i,j,a,b,stop);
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
    def mul(f,g):return {(k+l,i+j) for k,i in f for l,j in g}
    @cache
    def arc(i,j):
        if (i,j)==(0,7):return {(0,1)}
        if j==i+1:return {(0,0)}
        if (i,j) in D:return {(D[i,j],0)}
        c,d=next((c,d) for c,d in T if i<c<j<d or c<i<d<j)
        w,x,y,z=sorted((c,d,i,j))
        return {(k-D[c,d],h) for k,h in mul(arc(w,x),arc(y,z))|mul(arc(w,z),arc(x,y))}
    f=[arc(0,i) for i in (1,3,5)];g=[arc(i,7) for i in (1,3,5)]
    return (g+f if right else f+g)+[mul(arc(3,5),arc(5,7)) if right else {(0,0)}]
buf=[]
for right in (False,True):
    buf.append("132")
    for T in TT:
        for f in half(T,right):
            buf.append(str(len(f)));buf.extend(f"{k} {j}" for k,j in f)
# Exclude the 38 already exhausted by exact coefficient tests, except for
# one cross-check. Hit a maximal mixed power early rather than extrapolate.
old=lambda i,j,a,b:(a+b<=3 or (a+b==4 and (i,j)!=(1,1)))
cases=[(i,j,a,b) for a,b in product(range(5),repeat=2) for i in range(2 if a else 1)
       for j in range(2 if b else 1) if not old(i,j,a,b)]
assert len(cases)==43
priority=[(0,0,1,1),(1,1,1,3),(1,1,2,2),(1,1,3,1),(1,0,4,4)]
cases=list(dict.fromkeys(priority+sorted(cases,key=lambda c:(sum(c[2:]),c))))
with TemporaryDirectory() as td:
    exe=Path(td)/"support"
    subprocess.run(["g++","-x","c++","-std=c++17","-O3","-o",str(exe),"-"],input=cpp,text=True,check=True)
    data="\n".join(buf+["258"]+[" ".join(map(str,c)) for c in cases])
    out=subprocess.run([exe],input=data,text=True,stdout=subprocess.PIPE,check=False)
    print(out.stdout,flush=True)
    assert out.returncode==0
    done=[line.split() for line in out.stdout.splitlines() if line.startswith("DONE")]
    assert done[0][5:7]==["1336886966","113898259"]
    print("Combined exact interval-support coverage across all 132^2 seed pairs:",
          len(done)+37,"parameter choices;",
          166562473791+sum(int(x[5]) for x in done[1:]),"nonempty rows;",
          28677698339+sum(int(x[6]) for x in done[1:]),"interior indices. This run tests support, not positive midpoint deficits.")
```
