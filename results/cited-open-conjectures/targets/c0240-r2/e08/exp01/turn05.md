```python
import shutil
import subprocess
import tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <map>
#include <memory>
#include <numeric>
#include <unordered_map>
#include <vector>
using namespace std;
using K=uint64_t;
using B=uint8_t;
using T=array<int,7>;
using R=array<B,128>;
int pc(int x){return __builtin_popcount((unsigned)x);}
int hi(int x){return 31-__builtin_clz((unsigned)x);}
int rot(int x,int h,int p){return ((x<<h)|(x>>(p-h)))&((1<<p)-1);}
int mul(int x,int a,int p){
    int y=0;for(int j=0;j<p;j++)if(x>>j&1)y|=1<<(a*j%p);return y;
}
int powi(int a,int n){int v=1;while(n-->0)v*=a;return v;}
struct E{int u,v,x;array<B,20> q{},ty{};};
struct Lattice{
    int p,m,N,F,nt,ty[128]{},phase[128]{},ma[7][20]{},shift[7][20]{},lane[128]{};
    vector<int> reps;
    vector<K> node;
    vector<E> edges;
    vector<B> feasible;
    vector<T> outer;
    int row(K U,int i){return (U>>(7*i))&127;}
    K extend(K U,int x){
        for(int i=p-1;i>=0;i--)if(x>>i&1)x^=row(U,i);
        if(!x)return U;
        int j=hi(x);
        for(int i=j+1;i<p;i++)if(row(U,i)>>j&1)U^=K(x)<<(7*i);
        return U|(K(x)<<(7*j));
    }
    K rotate(K U,int h){
        K V=0;for(int i=0;i<p;i++)V=extend(V,rot(row(U,i),h,p));return V;
    }
    R ranks(K U){
        int w[128]={},n=1;
        for(int i=0;i<p;i++)if(int x=row(U,i)){
            for(int j=0;j<n;j++)w[n+j]=w[j]^x;n*=2;
        }
        R z{},r{};
        for(int j=0;j<n;j++)z[w[j]]=1;
        for(int i=1;i<N;i*=2)for(int s=0;s<N;s++)if(s&i)z[s]+=z[s^i];
        for(int s=0;s<N;s++)r[s]=hi(n)-hi(z[F^s]);
        return r;
    }
    template<class Fun>void multisets(Fun fn){
        T t{};
        auto go=[&](auto&self,int j,int lo)->void{
            if(j==m){fn(t);return;}
            for(int i=lo;i<nt;i++){t[j]=i;self(self,j+1,i);}
        };go(go,0,0);
    }
    int key(const T&t){
        int z=0;for(int j=0;j<m;j++)z=z*nt+t[j];return z;
    }
    Lattice(int pp):p(pp),m(35/p),N(1<<p),F(N-1){
        for(int s=0;s<N;s++){
            int r=s;for(int h=1;h<p;h++)r=min(r,rot(s,h,p));
            if(r==s)reps.push_back(r);
            for(int j=0;j<p;j++)if(s>>j&1)lane[s]|=1<<(4*j);
        }
        nt=reps.size();
        for(int i=0;i<nt;i++)for(int h=p-1;h>=0;h--){
            int s=rot(reps[i],h,p);ty[s]=i;phase[s]=h;
        }
        for(int a=1;a<p;a++)for(int i=0;i<nt;i++){
            int z=mul(reps[i],a,p);ma[a][i]=ty[z];shift[a][i]=phase[z];
        }
        for(int a=1;a<m;a++)for(int b=0;b<m;b++){
            T g{};for(int i=0;i<m;i++)g[i]=(a*i+b)%m;outer.push_back(g);
        }
        unordered_map<K,int> owner;owner[0]=0;node.push_back(0);
        unordered_map<K,R> cache;
        auto rk=[&](K U)->const R&{
            auto it=cache.find(U);
            if(it!=cache.end())return it->second;
            return cache.emplace(U,ranks(U)).first->second;
        };
        for(int u=0;u<(int)node.size();u++){
            K U=node[u];int fr=0;
            for(int i=0;i<p;i++)if(!row(U,i))fr|=1<<i;
            bool cyc=rotate(U,1)==U;vector<int> used;
            auto &ru=rk(U);
            for(int x=fr;x;x=(x-1)&fr){
                K V=extend(U,x);auto it=owner.find(V);int v;
                if(it==owner.end()){
                    v=node.size();node.push_back(V);
                    for(int h=0;h<p;h++)owner[rotate(V,h)]=v;
                }else v=it->second;
                if(cyc){
                    if(find(used.begin(),used.end(),v)!=used.end())continue;
                    used.push_back(v);
                }
                assert(v>u);
                auto &rv=rk(V);E e{};e.u=u;e.v=v;e.x=x;
                for(int i=0;i<nt;i++){
                    int q=0;
                    for(int h=0;h<p;h++){
                        int s=rot(reps[i],h,p);
                        int d=rv[s]-ru[s];assert(d==0||d==1);q|=d<<h;
                    }
                    e.q[i]=q;e.ty[i]=ty[q];
                }edges.push_back(e);
            }
        }
        assert(owner.size()==(p==5?374:29212));
        feasible.resize(powi(nt,m));
        multisets([&](T t){
            vector<int> q;int sum=0;
            for(int j=0;j<m;j++)if(t[j]&&t[j]!=nt-1){
                q.push_back(reps[t[j]]);sum+=pc(q.back());
            }
            int v=q.empty()?2:0;
            if(!q.empty()&&sum%p==0){
                int goal=sum/p*lane[F];
                auto go=[&](auto&self,int j,int acc)->bool{
                    if(j==(int)q.size())return acc==goal;
                    for(int h=0;h<p;h++)
                        if(self(self,j+1,acc+lane[rot(q[j],h,p)]))return true;
                    return false;
                };v=go(go,1,lane[q[0]]);
            }
            do{feasible[key(t)]=v;}while(next_permutation(t.begin(),t.begin()+m));
        });
    }
    int state(const E&e,const T&t){
        int z=0;for(int j=0;j<m;j++)z=z*nt+e.ty[t[j]];return feasible[z];
    }
    int sieve(const T&t,vector<int>&core){
        vector<B> dp(node.size());dp[0]=2;
        for(auto&e:edges)if(dp[e.u]>dp[e.v]){
            int d=min<int>(dp[e.u],state(e,t));if(d>dp[e.v])dp[e.v]=d;
        }
        if(dp.back()!=1)return dp.back();
        vector<B> back(node.size());back.back()=1;
        for(int i=(int)edges.size()-1;i>=0;i--){
            auto&e=edges[i];
            if(dp[e.u]&&back[e.v]&&state(e,t)){core.push_back(i);back[e.u]=1;}
        }
        reverse(core.begin(),core.end());return 1;
    }
};
// Phase vectors modulo global translation: first partial fiber has phase 0.
struct Lift{int bins,stride;vector<int> ids;vector<K> dense;};
struct Phase{
    int p,m,P,W;vector<int> slots;vector<T> digits;map<int,Lift> lifts;
    Phase(int pp,int mm,int partial):p(pp),m(mm){
        for(int j=0;j<m;j++)if(partial>>j&1)slots.push_back(j);
        P=powi(p,max(0,int(slots.size())-1));W=(P+63)/64;digits.resize(P);
        for(int z=0;z<P;z++){
            int x=z;for(int j=1;j<(int)slots.size();j++){digits[z][slots[j]]=x%p;x/=p;}
        }
    }
    Lift& lift(int mask){
        auto it=lifts.find(mask);if(it!=lifts.end())return it->second;
        Lift &a=lifts[mask];a.bins=powi(p,pc(mask)-1);a.stride=P/a.bins;
        vector<int> cnt(a.bins);a.ids.resize(P);
        if(a.bins<=48)a.dense.resize(a.bins*W);
        int j0=__builtin_ctz((unsigned)mask);
        for(int z=0;z<P;z++){
            int b=0;
            for(int j=m-1;j>j0;j--)if(mask>>j&1)
                b=b*p+(digits[z][j]-digits[z][j0]+p)%p;
            a.ids[b*a.stride+cnt[b]++]=z;
            if(!a.dense.empty())a.dense[b*W+z/64]|=K(1)<<(z%64);
        }
        for(int c:cnt)assert(c==a.stride);
        return a;
    }
};
struct Sol{int label;array<B,7> A{};};
struct Sig{int vars=0,k=0;vector<Sol> sol;Lift*lift=nullptr;};
struct CE{int u,v,s,id;};
struct Core{
    Lattice& f;Phase& ph;int n=0;
    vector<CE> edges;vector<Sig> sig;
    Core(Lattice&f,Phase&ph,const T&t,const vector<int>&ids):f(f),ph(ph){
        vector<int> remap(f.node.size(),-1);vector<B> hit(f.node.size());
        for(int i:ids){hit[f.edges[i].u]=hit[f.edges[i].v]=1;}
        for(int i=0;i<(int)hit.size();i++)if(hit[i])remap[i]=n++;
        unordered_map<K,int> idx;
        for(int i:ids){
            auto&e=f.edges[i];T q{};int h0=0;
            for(int j=0;j<f.m;j++)if(e.q[t[j]]&&e.q[t[j]]!=f.F){
                h0=(f.p-f.phase[e.q[t[j]]])%f.p;break;
            }
            K key=0;for(int j=0;j<f.m;j++){
                q[j]=rot(e.q[t[j]],h0,f.p);key=(key<<f.p)|q[j];
            }
            auto entry=idx.emplace(key,sig.size());
            if(entry.second){
                Sig s;vector<int> pos;int c=0,sum=0;
                for(int j=0;j<f.m;j++){
                    sum+=pc(q[j]);
                    if(q[j]==f.F)c|=1<<j;
                    else if(q[j]){pos.push_back(j);s.vars|=1<<j;}
                }
                assert(sum%f.p==0);s.k=sum/f.p;
                if(s.vars){
                    assert(pos.size()>=2);
                    s.lift=&ph.lift(s.vars);T zz{};int goal=(s.k-pc(c))*f.lane[f.F];
                    auto go=[&](auto&self,int j,int acc,int label,int pw)->void{
                        if(j==(int)pos.size()){
                            if(acc!=goal)return;
                            Sol sol{};sol.label=label;
                            for(int h=0;h<f.p;h++){
                                int A=c;
                                for(int u:pos)if(q[u]>>((h+zz[u])%f.p)&1)A|=1<<u;
                                assert(pc(A)==s.k);sol.A[h]=A;
                            }s.sol.push_back(sol);return;
                        }
                        int u=pos[j];
                        for(int z=0;z<f.p;z++){
                            zz[u]=z;
                            self(self,j+1,acc+f.lane[rot(q[u],(f.p-z)%f.p,f.p)],label+pw*z,pw*f.p);
                        }
                    };go(go,1,f.lane[q[pos[0]]],0,1);
                    assert(!s.sol.empty());
                }sig.push_back(move(s));
            }
            edges.push_back({remap[e.u],remap[e.v],entry.first->second,i});
        }
    }
};
bool tight(int m,int k,int mask){
    if(m==5||k==2)return !(mask&(mask-1));
    if(k==3)return (mask&~6)==0||(mask&~27)==0||(mask&~29)==0;
    if(k==4)return (mask&~10)==0||(mask&~23)==0||(mask&~29)==0;
    if(k==5)return mask!=7;
    return true;
}
int typebit[8][128]{};
void inittypes(int m){
    int cnt[8]{};
    for(int s=0;s<(1<<m);s++){
        int r=s;for(int h=0;h<m;h++)r=min(r,rot(s,h,m));
        if(r==s)typebit[m][s]=1<<cnt[pc(s)]++;
        else typebit[m][s]=typebit[m][r];
    }
}
vector<K> full(Phase&ph){
    vector<K>d(ph.W,~K(0));if(ph.P%64)d.back()=(K(1)<<(ph.P%64))-1;return d;
}
vector<K> solve(Core&core,const T&pos){
    auto &f=core.f;auto &ph=core.ph;int W=ph.W;
    array<int,128> tb{};
    for(int s=0;s<(1<<f.m);s++){
        int v=0;for(int j=0;j<f.m;j++)if(s>>j&1)v|=1<<pos[j];
        tb[s]=typebit[f.m][v];
    }
    vector<K> dp(core.n*W),cache(core.sig.size()*W);
    vector<B> live(core.n),built(core.sig.size());
    auto all=full(ph);copy(all.begin(),all.end(),dp.begin());live[0]=1;
    for(auto&e:core.edges)if(live[e.u]){
        auto&s=core.sig[e.s];K*d=dp.data()+e.v*W,*a=dp.data()+e.u*W;
        if(!s.vars){for(int w=0;w<W;w++)d[w]|=a[w];live[e.v]=1;continue;}
        K*b=cache.data()+e.s*W;
        if(!built[e.s]){
            auto &l=*s.lift;
            for(auto&v:s.sol){
                int types=0;for(int h=0;h<f.p;h++)types|=tb[v.A[h]];
                if(!tight(f.m,s.k,types))continue;
                if(!l.dense.empty()){
                    auto*ss=l.dense.data()+v.label*W;for(int w=0;w<W;w++)b[w]|=ss[w];
                }else{
                    auto*ss=l.ids.data()+v.label*l.stride;
                    for(int j=0;j<l.stride;j++)b[ss[j]/64]|=K(1)<<(ss[j]%64);
                }
            }built[e.s]=1;
        }
        K nz=0;for(int w=0;w<W;w++){K v=a[w]&b[w];d[w]|=v;nz|=v;}
        if(nz)live[e.v]=1;
    }
    return vector<K>(dp.end()-W,dp.end());
}
// Save the p=5 pass predicate, including its action on layouts, for exact
// union counts when processing the transposed p=7 fibers.
struct Store{T pos{};vector<int> slots;vector<K> pass;bool all;};
struct Ref{int id=0;B inva=0,gi=0;};
struct Lookup{
    vector<Ref> ref;vector<Store> store;int ty[32]{},ip[5][32]{};vector<T> ig;
    Lookup():ref(1<<21){}
    void init(Lattice&f){
        copy(f.ty,f.ty+32,ty);
        for(int a=1;a<5;a++)for(int x=0;x<32;x++)ip[a][x]=f.phase[mul(x,a,5)];
        for(auto&g:f.outer){T v{};for(int i=0;i<7;i++)v[g[i]]=i;ig.push_back(v);}
    }
    void add(Lattice&f,Phase&ph,const T&lay,const T&pos,const vector<K>&pass){
        bool all=pass==full(ph);
        store.push_back({pos,ph.slots,all?vector<K>{}:pass,all});int id=store.size();
        for(int a=1;a<5;a++){
            int ia=1;while(a*ia%5!=1)ia++;
            for(int gi=0;gi<(int)ig.size();gi++){
                int key=0;auto &g=f.outer[gi];
                for(int j=0;j<7;j++)key=8*key+f.ma[a][lay[g[j]]];
                assert(!ref[key].id||ref[key].id==id);
                ref[key]={id,(B)ia,(B)gi};
            }
        }
    }
    bool check(const T&rows){
        int key=0;for(int x:rows)key=8*key+ty[x];
        Ref v=ref[key];if(!v.id)return false;
        auto&s=store[v.id-1];if(s.all)return true;
        auto digit=[&](int j){return ip[v.inva][rows[ig[v.gi][s.pos[j]]]];};
        int z=0,h=s.slots.empty()?0:digit(s.slots.front());
        for(int j=(int)s.slots.size()-1;j>0;j--)z=z*5+(digit(s.slots[j])-h+5)%5;
        return s.pass[z/64]>>(z%64)&1;
    }
};
long long strictc[8][36]{},extra[8][36]{},both[36]{};
void run(int p,Lookup&look){
    Lattice f(p);int m=f.m;
    if(p==5)look.init(f);
    map<int,unique_ptr<Phase>> phases;
    bool example=false;
    f.multisets([&](T t){
        int b=0,partial=0;
        for(int j=0;j<m;j++){
            b+=pc(f.reps[t[j]]);if(t[j]&&t[j]!=f.nt-1)partial|=1<<j;
        }
        if(b<4||b>25)return;
        vector<int> autos;
        for(int a=1;a<p;a++){
            T s{};for(int j=0;j<m;j++)s[j]=f.ma[a][t[j]];
            sort(s.begin(),s.begin()+m);
            if(s<t)return;if(s==t)autos.push_back(a);
        }
        vector<int> ids;int state=f.sieve(t,ids);if(!state)return;
        auto &ptr=phases[partial];if(!ptr)ptr=make_unique<Phase>(p,m,partial);
        auto &ph=*ptr;
        unique_ptr<Core> core;if(state==1)core=make_unique<Core>(f,ph,t,ids);
        T lay=t;
        do{
            vector<pair<int,int>> stab;bool least=true;
            for(int a:autos){
                T s{};for(int j=0;j<m;j++)s[j]=f.ma[a][lay[j]];
                for(int gi=0;gi<(int)f.outer.size();gi++){
                    auto &g=f.outer[gi];int j=0;while(j<m&&s[g[j]]==lay[j])j++;
                    if(j==m)stab.emplace_back(a,gi);
                    else if(s[g[j]]<lay[j]){least=false;break;}
                }if(!least)break;
            }
            if(!least)continue;
            T pos{},ip{};iota(pos.begin(),pos.begin()+m,0);
            stable_sort(pos.begin(),pos.begin()+m,[&](int i,int j){return lay[i]<lay[j];});
            for(int j=0;j<m;j++)ip[pos[j]]=j;
            auto pass=state==2?full(ph):solve(*core,pos);
            if(none_of(pass.begin(),pass.end(),[](K x){return x!=0;}))continue;
            if(p==5)look.add(f,ph,lay,pos,pass);
            vector<K> unseen=pass;
            for(int w=0;w<ph.W;w++)while(unseen[w]){
                int z=w*64+__builtin_ctzll(unseen[w]);
                auto&dig=ph.digits[z];
                for(auto [a,gi]:stab){
                    auto &g=f.outer[gi];
                    auto val=[&](int j){int u=ip[g[pos[j]]];return a*dig[u]+f.shift[a][t[u]];};
                    int h=ph.slots.empty()?0:val(ph.slots[0]),zz=0;
                    for(int j=(int)ph.slots.size()-1;j>0;j--)
                        zz=zz*p+(val(ph.slots[j])-h+p*p)%p;
                    assert(pass[zz/64]>>(zz%64)&1);
                    unseen[zz/64]&=~(K(1)<<(zz%64));
                }
                (state==2?strictc[p][b]:extra[p][b])++;
                T raw{};for(int j=0;j<m;j++)raw[pos[j]]=rot(f.reps[t[j]],dig[j],p);
                if(p==7){
                    T transpose{};for(int i=0;i<5;i++)for(int j=0;j<7;j++)
                        if(raw[i]>>j&1)transpose[j]|=1<<i;
                    both[b]+=look.check(transpose);
                }
                if(!example&&state==1){
                    // Recover a flag for this particular B; recompute every A_h
                    // directly from the actual restricted binary ranks.
                    vector<int> par(f.node.size(),-1);par[0]=-2;
                    for(int id:ids){
                        auto&e=f.edges[id];if(par[e.u]==-1||par[e.v]!=-1)continue;
                        int k=-1,mask=0;bool good=true;
                        for(int h=0;h<p;h++){
                            int A=0;for(int j=0;j<m;j++)
                                if(e.q[f.ty[raw[j]]]>>((h+f.phase[raw[j]])%p)&1)A|=1<<j;
                            if(k<0)k=pc(A);good&=pc(A)==k;mask|=typebit[m][A];
                        }
                        if(good&&tight(m,k,mask))par[e.v]=id;
                    }
                    assert(par.back()!=-1);
                    vector<int> path;for(int v=f.node.size()-1;v;){
                        path.push_back(par[v]);v=f.edges[par[v]].u;
                    }reverse(path.begin(),path.end());assert((int)path.size()==p);
                    printf("relaxed-only example p=%d b=%d fiber masks:",p,b);
                    for(int j=0;j<m;j++)printf(" %d",raw[j]);
                    puts("");K U=0;int ks=0;
                    for(int id:path){
                        auto&e=f.edges[id];int h=0;
                        while(h<p&&f.rotate(f.node[e.u],h)!=U)h++;
                        assert(h<p);int x=rot(e.x,h,p);K V=f.extend(U,x);
                        R ru=f.ranks(U),rv=f.ranks(V);int k=-1,mask=0;
                        printf("  row %d; A_h masks:",x);
                        for(int h=0;h<p;h++){
                            int A=0;for(int j=0;j<m;j++){
                                int s=rot(raw[j],h,p);
                                if(rv[s]>ru[s])A|=1<<j;
                            }printf(" %d",A);
                            if(k<0)k=pc(A);assert(pc(A)==k);mask|=typebit[m][A];
                        }
                        assert(tight(m,k,mask));ks+=k;U=V;
                        printf("; clique %d\n",1<<(m-k));
                    }assert(ks==b);fflush(stdout);example=true;
                }
            }
        }while(next_permutation(lay.begin(),lay.begin()+m));
    });
    long long sc=0,ex=0;for(int b=4;b<=25;b++){sc+=strictc[p][b];ex+=extra[p][b];}
    assert(sc==(p==5?87810:1794841));
    printf("p%d strict %lld additional relaxed %lld\n",p,sc,ex);fflush(stdout);
}
int main(){
    inittypes(5);inittypes(7);Lookup look;run(5,look);run(7,look);
    long long den[]={76,409,1998,8109,28260,84400,219207,497574,994796,
        1759248,2764181,3869216,4836286,5405026,5405026,4836286,3869216,
        2764181,1759248,994796,497574,219207};
    puts("b Burnside strict5 extra5 strict7 extra7 both_relaxed union unresolved");
    long long sums[8]{};
    for(int b=4;b<=25;b++){
        long long a=strictc[5][b]+extra[5][b],c=strictc[7][b]+extra[7][b],u=a+c-both[b];
        assert(both[b]<=min(a,c)&&u<=den[b-4]);
        long long v[]={den[b-4],strictc[5][b],extra[5][b],strictc[7][b],extra[7][b],both[b],u,den[b-4]-u};
        printf("%d",b);for(int i=0;i<8;i++){printf(" %lld",v[i]);sums[i]+=v[i];}puts("");
    }
    printf("sum");for(auto x:sums)printf(" %lld",x);puts("");
}
'''
with tempfile.TemporaryDirectory(dir=".") as d:
    w = Path(d).resolve()
    (w/"flag.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3","-o","flag","flag.cpp"],cwd=w,check=True)
    subprocess.run([str(w/"flag")],cwd=w,check=True)
```
