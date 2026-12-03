```python
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run, TimeoutExpired
from time import monotonic
import sys

# Called only if fixed-point intervals overlap and symbolic cancellation is incomplete.
fallback = r'''
from math import isqrt
import sys
a = list(map(int, sys.argv[1:]))
q = 10**24
while True:
    lo = hi = 0
    for k,v in zip(a[::2],a[1::2]):
        x = isqrt(q*q//k)
        lo += v*x + min(0,v)
        hi += v*x + max(0,v)
    if lo > 0 or hi < 0:
        print(1 if lo > 0 else -1)
        break
    q *= q
'''

source = r'''
#include <bits/stdc++.h>
using namespace std;
using V=vector<int>; using Gp=vector<V>; using P=pair<int,int>; using M=map<int,int>;
using I=long long; using U=unsigned long long; using Z=__int128_t;
constexpr I Q=1000000000000LL;
constexpr int MAXM=17,K=4*MAXM*MAXM;
I W[K+1],H[2*MAXM+1],den=1;
int squarepart[K+1],sf[K+1];
int pc(int x){return __builtin_popcount(x);}
int bit(int x){return __builtin_ctz(x);}
I root(Z n){
    I x=sqrtl((long double)n);
    while(Z(x+1)*(x+1)<=n)++x;
    while(Z(x)*x>n)--x;
    return x;
}
int sgn(const M &c){
    I lo=0,hi=0;
    for(auto [k,v]:c){lo+=v*W[k]+min(v,0);hi+=v*W[k]+max(v,0);}
    if(lo>0)return 1;if(hi<0)return -1;
    map<int,Z> a;
    for(auto [k,v]:c)if(v)a[sf[k]]+=Z(v)*(den/squarepart[k]);
    bool nz=false;for(auto [k,v]:a)if(v)nz=true;
    if(!nz)return 0;
    string cmd="./python-exact exact.py";
    for(auto [k,v]:c)if(v)cmd+=" "+to_string(k)+" "+to_string(v);
    FILE *p=popen(cmd.c_str(),"r");assert(p);
    int s=0;assert(fscanf(p,"%d",&s)==1);assert(pclose(p)==0&&abs(s)==1);return s;
}
V canon(const V &A,V cells){
    int n=A.size();
    while(int(cells.size())<n){
        V out;
        for(int cell:cells){
            if(!(cell&(cell-1))){out.push_back(cell);continue;}
            map<U,int> bins;
            for(int t=cell;t;t&=t-1){
                int v=bit(t);U key=0;
                for(int s:cells)key=(key<<4)|pc(A[v]&s);
                bins[key]|=1<<v;
            }
            for(auto [k,s]:bins)out.push_back(s);
        }
        if(out.size()==cells.size())break;
        cells.swap(out);
    }
    if(int(cells.size())==n){
        V ans(n);
        for(int i=0;i<n;++i)for(int j=0;j<n;++j)
            if(A[bit(cells[i])]&cells[j])ans[i]|=1<<j;
        return ans;
    }
    int z=-1;
    for(int i=0;i<int(cells.size());++i)
        if(pc(cells[i])>1&&(z<0||pc(cells[i])<pc(cells[z])))z=i;
    int cell=cells[z],reps=0;V best;
    for(int t=cell;t;t&=t-1){
        int u=bit(t);bool twin=false;
        for(int s=reps;s;s&=s-1){
            int v=bit(s);
            if(!((A[u]^A[v])&~((1<<u)|(1<<v)))){twin=true;break;}
        }
        if(twin)continue;
        reps|=1<<u;V p=cells;p[z]=1<<u;
        p.insert(p.begin()+z+1,cell^(1<<u));
        V a=canon(A,p);if(best.empty()||a<best)best=move(a);
    }
    return best;
}
Gp aut(const V &A){
    int n=A.size();Gp out;V g(n);
    auto rec=[&](auto &self,int i,int unused)->void{
        if(i==n){out.push_back(g);return;}
        for(int t=unused;t;t&=t-1){
            int v=bit(t);if(pc(A[i])!=pc(A[v]))continue;
            bool ok=true;
            for(int j=0;j<i;++j)if(((A[i]>>j)^(A[v]>>g[j]))&1){ok=false;break;}
            if(ok){g[i]=v;self(self,i+1,unused^(1<<v));}
        }
    };rec(rec,0,(1<<n)-1);return out;
}
Gp stab(const V &v,const Gp &G){
    Gp out;
    for(auto &g:G){
        int j=0;while(j<int(v.size())&&v[g[j]]==v[j])++j;
        if(j==int(v.size()))out.push_back(g);
        else if(v[g[j]]<v[j])return {};
    }
    return out;
}
int comps(const V &A){
    int todo=(1<<A.size())-1,ans=0;
    while(todo){
        ++ans;int f=todo&-todo;todo^=f;
        while(f){
            int u=bit(f);f&=f-1;int add=A[u]&todo;todo^=add;f|=add;
        }
    }
    return ans;
}
template<class F> void alloc(const V &cap,int total,F emit){
    V x(cap.size()),suffix(cap.size()+1);
    for(int i=int(cap.size())-1;i>=0;--i)suffix[i]=suffix[i+1]+cap[i];
    auto rec=[&](auto &self,int i,int left)->void{
        if(i==int(cap.size())){if(!left)emit(x);return;}
        for(x[i]=max(0,left-suffix[i+1]);x[i]<=min(cap[i],left);++x[i])
            self(self,i+1,left-x[i]);
    };rec(rec,0,total);
}
P image(P e,const V &g){
    if(e.second<0)return {g[e.first],-1};
    return minmax(g[e.first],g[e.second]);
}
struct Search{
    int m;I graphs=0,degreeorbits=0,survivors=0,parities=0,near=LLONG_MAX;
    M best;string certificate;
    explicit Search(int size):m(size){}
    void process(const V &A){
        int b=A.size();++graphs;
        V deg(b),base(b),d(b);vector<P>E;
        int bs=0;I hs=0;
        for(int i=0;i<b;++i){
            deg[i]=pc(A[i]);base[i]=max(3,deg[i]);bs+=base[i];hs+=H[base[i]];
            for(int t=A[i]&~((2<<i)-1);t;t&=t-1)E.emplace_back(i,bit(t));
        }
        int j=E.size(),q=comps(A),h=j-b+q;
        I lim=(h+1+2*b)*Q;
        if(!h||hs>=lim)return;
        Gp autos;
        auto degrees=[&](auto &self,int k,int budget,I z)->void{
            if(k<b){
                for(int e=0;e<=budget;++e){
                    d[k]=base[k]+e;
                    I zz=z+H[d[k]]-H[base[k]];
                    if(zz>=lim)break;
                    self(self,k+1,budget-e,zz);
                }
                return;
            }
            int p=budget;if(p>m-j)return;
            if(z+b>=lim){
                M v;v[1]=-(h+1+2*b);
                for(int x:d)v[2*x]+=2*x;
                if(sgn(v)>=0)return;
            }
            if(autos.empty())autos=aut(A);
            Gp gd=stab(d,autos);if(gd.empty())return;
            ++degreeorbits;
            if(m-j-p<q-1)return;
            V cap(b);for(int i=0;i<b;++i)cap[i]=d[i]-deg[i];
            for(int L=0;L<=p;++L)alloc(cap,L,[&](const V &l){
                Gp gl=stab(l,gd);if(gl.empty())return;
                V rem(b);M twice;
                for(auto [u,v]:E)twice[d[u]*d[v]]+=2;
                for(int i=0;i<b;++i){
                    rem[i]=cap[i]-l[i];
                    twice[2*d[i]]+=2*rem[i];twice[d[i]]+=2*l[i];
                }
                twice[2]+=2*(p-L);
                int target=b+p+q+1-L,n0=b+p+m-j-L;
                M test=twice;test[1]-=target;if(sgn(test)>=0)return;
                I form=0;for(auto [k,num]:twice)form+=num*W[k];
                alloc(rem,p-L,[&](const V &s){
                    Gp gs=stab(s,gl);if(gs.empty())return;
                    V r(b);for(int i=0;i<b;++i)r[i]=rem[i]-s[i];
                    vector<P> sub;
                    auto pairup=[&](auto &again,int start)->void{
                        int i=0;while(i<b&&!r[i])++i;
                        if(i<b){
                            int low=(!sub.empty()&&sub.back().first==i)?start:i;
                            for(int v=low;v<b;++v)if(r[v]>(v==i)){
                                --r[i];--r[v];sub.emplace_back(i,v);
                                again(again,v);
                                sub.pop_back();++r[i];++r[v];
                            }
                            return;
                        }
                        V B=A;for(auto [u,v]:sub){B[u]|=1<<v;B[v]|=1<<u;}
                        if(comps(B)!=1)return;
                        Gp gg;
                        for(auto &g:gs){
                            vector<P> t;for(P e:sub)t.push_back(image(e,g));
                            sort(t.begin(),t.end());if(t<sub)return;if(t==sub)gg.push_back(g);
                        }
                        ++survivors;map<P,int> mult;
                        for(P e:sub)++mult[e];
                        for(int i=0;i<b;++i)if(s[i])mult[{i,-1}]=s[i];
                        vector<P>keys;V cnt;
                        for(auto [e,num]:mult){keys.push_back(e);cnt.push_back(num);}
                        Gp perms;
                        for(auto &g:gg){
                            V v;for(P e:keys)v.push_back(lower_bound(keys.begin(),keys.end(),image(e,g))-keys.begin());
                            perms.push_back(v);
                        }
                        V par(keys.size());
                        auto parity=[&](auto &walk,int t)->void{
                            if(t<int(keys.size())){
                                for(par[t]=0;par[t]<=cnt[t];++par[t])walk(walk,t+1);
                                return;
                            }
                            for(auto &g:perms){
                                int a=0;while(a<t&&par[g[a]]==par[a])++a;
                                if(a<t&&par[g[a]]<par[a])return;
                            }
                            ++parities;
                            U adj[64]={};int n=b;
                            auto edge=[&](int a,int v){
                                assert(a!=v && !(adj[a]>>v&1));
                                adj[a]|=1ULL<<v;adj[v]|=1ULL<<a;
                            };
                            auto chain=[&](int u,int v,int len){
                                if(v==-1)v=n++;
                                while(--len){edge(u,n);u=n++;}
                                edge(u,v);
                            };
                            for(auto [u,v]:E)edge(u,v);
                            for(int u=0;u<b;++u)for(int a=0;a<l[u];++a)chain(u,-1,1);
                            for(int a=0;a<t;++a){
                                auto [u,v]=keys[a];
                                for(int f=0;f<cnt[a];++f)
                                    chain(u,v,2+(u==v)+(f<par[a]));
                            }
                            assert(n<64);U full=(1ULL<<n)-1;int rad=n,ecc[64];
                            for(int u=0;u<n;++u){
                                U seen=1ULL<<u,front=seen;int e=0;
                                while(seen!=full){
                                    U next=0;
                                    while(front){next|=adj[__builtin_ctzll(front)];front&=front-1;}
                                    front=next&~seen;assert(front);seen|=front;++e;
                                }
                                ecc[u]=e;rad=min(rad,e);
                            }
                            assert(n-2*rad>=m-b-h-1);
                            int offset=n-n0-2*rad;I approx=form+Q*offset;
                            if(near!=LLONG_MAX && approx>near+8*m)return;
                            M current=twice;current[1]+=offset;
                            if(near!=LLONG_MAX && approx>=near-8*m){
                                M diff=current;for(auto [k,v]:best)diff[k]-=v;
                                if(sgn(diff)>=0)return;
                            }
                            best=current;near=approx;
                            ostringstream os;map<P,int>pairs;
                            os<<"m,b,p,c,h="<<m<<","<<b<<","<<p<<","<<m-b-p+1<<","<<h
                              <<" radius="<<rad<<" ecc=";
                            for(int u=0;u<n;++u)os<<ecc[u]<<",";
                            os<<" edges=";int D[64];
                            for(int u=0;u<n;++u)D[u]=__builtin_popcountll(adj[u]);
                            for(int u=0;u<n;++u)for(int v=u+1;v<n;++v)if(adj[u]>>v&1){
                                ++pairs[minmax(D[u],D[v])];os<<"("<<u<<","<<v<<")";
                            }
                            os<<" degree_pairs=";M check;check[1]=-2*rad;
                            for(auto [e,num]:pairs){
                                os<<"("<<e.first<<","<<e.second<<"):"<<num<<" ";
                                check[e.first*e.second]+=2*num;
                            }
                            for(auto [k,v]:current)check[k]-=v;
                            assert(sgn(check)==0);
                            certificate=os.str();
                            if(sgn(current)<0){cout<<"STRICT HIT "<<certificate<<endl;exit(0);}
                        };parity(parity,0);
                    };pairup(pairup,0);
                });
            });
        };degrees(degrees,0,2*m-bs,hs);
    }
    void runall(){
        set<V> level{{0}};
        for(int b=1;b<=2*m/3;++b){
            for(const V &A:level)process(A);
            cout<<"m="<<m<<" finished b="<<b<<" direct graphs="<<graphs
                <<" cumulative parity orbits="<<parities<<endl;
            if(b+1>2*m/3)break;
            set<V> next;vector<V> masks(b+1);
            for(int x=0;x<(1<<b);++x)masks[pc(x)].push_back(x);
            for(const V &A:level){
                int total=0,mind=b,bs=0,grow=0,mins=0;
                for(int i=0;i<b;++i){
                    int deg=pc(A[i]);total+=deg;mind=min(mind,deg);bs+=max(3,deg);
                    if(deg>=3)grow|=1<<i;
                }
                for(int i=0;i<b;++i)if(pc(A[i])==mind)mins|=1<<i;
                for(int k=0;k<=min({mind+1,b,m-total/2});++k){
                    if(bs+max(3,k)>2*m)break;
                    for(int x:masks[k]){
                        if(k>mind&&(x&mins)!=mins)continue;
                        if(bs+max(3,k)+pc(grow&x)>2*m)continue;
                        V B=A;for(int t=x;t;t&=t-1)B[bit(t)]|=1<<b;
                        B.push_back(x);next.insert(canon(B,{(2<<b)-1}));
                    }
                }
            }
            level.swap(next);
        }
        cout<<"EXHAUSTED m="<<m<<" direct_branch_graphs="<<graphs
            <<" h_pass_degree_orbits="<<degreeorbits<<" surviving_direct_set_orbits="<<survivors
            <<" parity_orbits="<<parities<<"\nCLOSEST "<<certificate<<endl;
        if(m==12)assert(graphs==1225&&degreeorbits==6997&&survivors==6024&&parities==22901);
    }
};
int main(){
    for(int i=1;i<=2*MAXM;++i)den=lcm(den,I(i));
    for(int k=1;k<=K;++k){
        W[k]=root(Z(Q)*Q/k);int f=1;
        for(int z=2;z*z<=k;++z)if(k%(z*z)==0)f=z;
        squarepart[k]=f;sf[k]=k/(f*f);assert(den%f==0);
    }
    for(int d=1;d<=2*MAXM;++d)H[d]=root(Z(2*d)*Q*Q);
    for(int m=12;m<=MAXM;++m)Search(m).runall();
}
'''
start = monotonic()
with TemporaryDirectory() as tmp:
    path = Path(tmp)
    (path/"test.cpp").write_text(source)
    (path/"exact.py").write_text(fallback)
    (path/"python-exact").symlink_to(sys.executable)
    run(["g++", "-std=c++17", "-O3", "test.cpp", "-o", "test"], cwd=path, check=True)
    try:
        run(["./test"], cwd=path, check=True, timeout=max(1, 287-(monotonic()-start)))
    except TimeoutExpired:
        print("Time limit; only EXHAUSTED sizes are complete.", flush=True)
```
