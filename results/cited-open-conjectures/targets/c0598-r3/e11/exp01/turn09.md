```python
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess
import networkx as nx

# Target (Delta,d,s)=(9,8,8) and (8,8,8), specifically the still-open
# representative roots K_c + isolates (including the independent root).
# R has 15 vertices, seven of them unmarked.
#
# Strengthen the minimal-Q argument: minimize the robber's connected
# induced territory Q within R while BOTH roamers may move in the FULL
# graph, with the third cop parked at h. Thus a required Q must remain
# resistant after giving the roamers any actual selected leaf b. This
# does not require first extending Q to all of R.
#
# Every component K of Q-N[x] must likewise resist one ambient roamer:
# project K to x, play the two-roamer winning strategy on smaller Q-K,
# and on a projected capture at x park that cop and reposition the other.
# A fold u->v in Q is impossible by the same projection. In particular
# the H-neighborhood masks within either mark class form an antichain.
#
# A row A=N(b) intersect Q, if nonempty, cannot be a clique. If it were,
# b guards A while the other roamer reaches x in A touching the robber's
# component C of Q-A. Now x guards A. Each component K of C-N(x) has a
# neighbor y in C adjacent to x; y is complete to K, since otherwise
# h,b,x,y,z,w induces P6 across an edge zw of K. Release b to reach y.
#
# Enumerate extras H; independent marks I; clique marks C anticomplete
# to I. For a clique mark v its entire anti-neighborhood in Q is already
# present after H,I,v. An induced P6 uses at most two clique marks.
cpp = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using M=uint32_t;
using U=__uint128_t;
int pc(M x){return __builtin_popcount(x);}
int ix(M x){return __builtin_ctz(x);}
int lo(U x){uint64_t a=x;return a?__builtin_ctzll(a):64+__builtin_ctzll(uint64_t(x>>64));}
int countU(U x){return __builtin_popcountll(uint64_t(x))+__builtin_popcountll(uint64_t(x>>64));}
M bit(int i){return M(1)<<i;}
U col(int i){return U(1)<<i;}
int e,id,prints=0;
long long ticks=0;
auto started=chrono::steady_clock::now();
double elapsed(){return chrono::duration<double>(chrono::steady_clock::now()-started).count();}
void check(){if((++ticks&511)==0 && elapsed()>258)throw runtime_error("limit");}
struct G{
    int n=0;array<M,20>a{};
    M full()const{return bit(n)-1;}
    G add(M z)const{
        G g=*this;
        for(M t=z;t;t&=t-1)g.a[ix(t)]|=bit(n);
        g.a[n]=z;++g.n;return g;
    }
    bool extend(int v,M allowed,int left)const{
        M z=a[v]&allowed;
        if(left==1)return z;
        allowed&=~a[v];
        for(;z;z&=z-1)if(extend(ix(z),allowed,left-1))return true;
        return false;
    }
    bool path()const{
        if(n<6)return false;
        for(int i=0;i<n;++i)if(extend(i,full()^bit(i),5))return true;
        return false;
    }
    bool degree()const{
        for(int i=0;i<n;++i)if(pc(a[i])>8)return false;
        return true;
    }
    M spread(M z)const{
        M v=z;for(;z;z&=z-1)v|=a[ix(z)];return v;
    }
    M component(M t)const{
        M f=t&-t,k=f;
        while(f){f=spread(f)&t&~k;k|=f;}
        return k;
    }
    bool fold()const{
        for(int i=0;i<n;++i)for(int j=0;j<n;++j)
            if(i!=j && !(a[i]&~(a[j]|bit(j))))return true;
        return false;
    }
    bool clique(M z)const{
        for(M t=z;t;t&=t-1)if(z&~(a[ix(t)]|(t&-t)))return false;
        return true;
    }
    bool onewin(M K)const{
        M T[20],S[20];
        for(int i=0;i<n;++i){
            T[i]=K&~(a[i]|bit(i));if(!T[i])return true;
        }
        for(;;){
            for(int i=0;i<n;++i)S[i]=spread(T[i]);
            bool changed=false;
            for(int i=0;i<n;++i){
                M z=T[i]&S[i];
                for(M t=a[i];t&&z;t&=t-1)z&=S[ix(t)];
                if(!z)return true;
                changed|=z!=T[i];T[i]=z;
            }
            if(!changed)return false;
        }
    }
    bool badanti(int x)const{
        M t=full()&~(a[x]|bit(x));
        if(!t)return true;
        while(t){
            M K=component(t);t^=K;
            if(pc(K)<4 || onewin(K))return true;
        }
        return false;
    }
    bool twowin(M K)const{
        M T[20][20],S[20][20],V[20][20];
        for(int i=0;i<n;++i)for(int j=0;j<n;++j){
            T[i][j]=K&~(a[i]|a[j]|bit(i)|bit(j));if(!T[i][j])return true;
        }
        for(;;){
            for(int i=0;i<n;++i)for(int j=0;j<n;++j)S[i][j]=spread(T[i][j]);
            for(int i=0;i<n;++i)for(int j=0;j<n;++j){
                M z=S[i][j];
                for(M t=a[i];t&&z;t&=t-1)z&=S[ix(t)][j];
                V[i][j]=z;
            }
            bool changed=false;
            for(int i=0;i<n;++i)for(int j=0;j<n;++j){
                M z=T[i][j]&V[i][j];
                for(M t=a[j];t&&z;t&=t-1)z&=V[i][ix(t)];
                if(!z)return true;
                changed|=z!=T[i][j];T[i][j]=z;
            }
            if(!changed)return false;
        }
    }
};
G H;
array<U,128> own,foreign,inc;
U single;
vector<array<unsigned char,128>> aut;
struct Counts{
    long long I=0,sets=0,structural=0,hard=0,withrow=0,cover=0;
    void plus(const Counts& o){
        I+=o.I;sets+=o.sets;structural+=o.structural;hard+=o.hard;
        withrow+=o.withrow;cover+=o.cover;
    }
    void out()const{cout<<I<<" "<<sets<<" "<<structural<<" "<<hard<<" "<<withrow<<" "<<cover;}
} cnt;
bool canonical(U I){
    for(const auto& p:aut){
        U J=0;for(U u=I;u;u&=u-1)J|=col(p[lo(u)]);
        U diff=I^J;
        if(diff && (J&(diff&-diff)))return false;
    }
    return true;
}
// No future mark is a neighbor of the owner leaf. Its possible
// Q-row is already a mask on H plus its owner. Every other mark imposes
// a necessary single-mark test, irrespective of its mark class.
bool columns(U marks){
    if(!marks)return true;
    int m[8],n=0;U pre[9],post=~U(0);
    pre[0]=~U(0);
    for(U t=marks;t;t&=t-1){
        m[n]=lo(t);pre[n+1]=pre[n]&foreign[m[n]];++n;
    }
    for(int i=n-1;i>=0;--i){
        if(!(pre[i]&post&own[m[i]]))return false;
        post&=foreign[m[i]];
    }
    return true;
}
void evaluate(const G& g){
    if(g.n<10)return;
    ++cnt.sets;
    if(g.component(g.full())!=g.full()||g.fold())return;
    for(int i=0;i<g.n;++i)if(g.badanti(i))return;
    ++cnt.structural;
    if(g.twowin(g.full()))return;
    ++cnt.hard;
    M cover=0;
    for(int i=e;i<=g.n;++i){
        if(i==g.n && g.n-e==8)break;
        M owner=i==g.n?0:bit(i);
        bool found=false;
        for(M m=0;m<bit(e);++m){
            M A=m|owner;
            if(!A || g.clique(A))continue;
            // For an owner absent from Q reserve its marked neighbor.
            if(pc(A)+(owner?0:1)>8)continue;
            G p=g.add(A).add(bit(g.n));
            if(p.path()||p.twowin(g.full()))continue;
            found=true;cover|=A;
        }
        if(owner&&!found)return;
    }
    ++cnt.withrow;
    if(cover!=g.full())return;
    ++cnt.cover;
    if(prints++<30){
        cout<<"UNRESOLVED ambient Q extras/atlas "<<e<<"/"<<id<<" masks";
        for(int i=0;i<g.n;++i)cout<<" "<<g.a[i];
        cout<<endl;
    }
}
void cliques(const G& g,int base,int c,U masks,U avail,const array<U,128>& ok){
    check();
    if(c>=2)evaluate(g);
    if(g.n==e+8 || g.n+countU(avail)<10)return;
    M C=g.full()&~(bit(base)-1);
    while(avail){
        int m=lo(avail);avail&=avail-1;
        U next=masks|col(m);
        if(!columns(next))continue;
        G p=g.add(M(m)|C);
        if(p.degree())cliques(p,base,c+1,next,avail&ok[m],ok);
    }
}
void independent(const G& g,U I,U avail){
    check();
    if(!canonical(I))return;
    ++cnt.I;
    evaluate(g);
    if(g.n==e+8)return;
    if(g.n<=e+6){
        U poss=0;array<U,128> ok{};
        for(U t=single;t;t&=t-1){
            int m=lo(t);bool fold=false;
            for(U u=I;u;u&=u-1)if(!(lo(u)&~m)){fold=true;break;}
            if(fold || !columns(I|col(m)))continue;
            G p=g.add(m);
            if(p.degree() && !p.path() && !p.badanti(g.n))poss|=col(m);
        }
        if(g.n+countU(poss)>=10 && countU(poss)>=2){
            for(U t=poss;t;t&=t-1){
                int m=lo(t);G p=g.add(m);
                for(U j=(t&(t-1))&inc[m];j;j&=j-1){
                    int z=lo(j);
                    if(!p.add(M(z)|bit(g.n)).path())ok[m]|=col(z);
                }
            }
            cliques(g,g.n,0,I,poss,ok);
        }
    }
    while(avail){
        int m=lo(avail);avail&=avail-1;
        if(!columns(I|col(m)))continue;
        G p=g.add(m);
        if(p.degree() && !p.path())independent(p,I|col(m),avail&inc[m]);
    }
}
void run(){
    if(e+8<10 || H.path())return;
    vector<int> p(e);for(int i=0;i<e;++i)p[i]=i;
    aut.clear();
    do{
        bool valid=true;
        for(int i=0;i<e&&valid;++i)for(int j=0;j<i;++j)
            if(((H.a[i]>>j)^(H.a[p[i]]>>p[j]))&1){valid=false;break;}
        if(valid){
            array<unsigned char,128> mp{};
            for(M m=1;m<bit(e);++m)mp[m]=mp[m&(m-1)]|(1<<p[ix(m)]);
            aut.push_back(mp);
        }
    }while(next_permutation(p.begin(),p.end()));
    U validrows=0;
    for(M r=0;r<bit(e);++r)if(!H.add(r).add(bit(e)).path())validrows|=col(r);
    single=0;U ind=0;
    for(M m=1;m<bit(e);++m){
        inc[m]=0;own[m]=foreign[m]=0;
        for(M z=1;z<bit(e);++z)if((z&~m)&&(m&~z))inc[m]|=col(z);
        G p=H.add(m);
        if(p.path())continue;
        for(U r=validrows;r;r&=r-1){
            M z=lo(r),A=z|bit(e);
            if(!p.clique(A) && !p.add(A).add(bit(e+1)).path())own[m]|=col(z);
            if(!p.add(z).add(bit(e+1)).path())foreign[m]|=col(z);
        }
        if(!own[m])continue;
        single|=col(m);
        bool fold=false;
        for(int i=0;i<e;++i)if(!(m&~(H.a[i]|bit(i))))fold=true;
        if(!fold)ind|=col(m);
    }
    independent(H,0,ind);
}
int main(){
    int last=-1,nH=0;Counts total;
    while(cin>>e>>id){
        if(last!=e){
            if(last>=0){cout<<"DONE extras "<<last<<" H "<<nH<<" counts ";total.out();cout<<endl;}
            last=e;nH=0;total=Counts{};
        }
        H=G{};H.n=e;for(int i=0;i<e;++i)cin>>H.a[i];
        cnt=Counts{};
        try{run();}
        catch(const runtime_error&){
            cout<<"UNFINISHED extras "<<e<<" first incomplete atlas "<<id<<" completed counts ";
            total.out();cout<<endl;return 0;
        }
        total.plus(cnt);++nH;
        if(e==7 && nH%100==0){
            cout<<"atlas prefix "<<nH<<" counts ";total.out();cout<<" sec "<<elapsed()<<endl;
        }
    }
    if(last>=0){cout<<"DONE extras "<<last<<" H "<<nH<<" counts ";total.out();cout<<endl;}
}
'''
cc = shutil.which("g++") or shutil.which("clang++")
if cc:
    atlas = nx.graph_atlas_g()
    data = []
    for e in range(8):
        for j, g in enumerate(g for g in atlas if len(g) == e):
            data.append(" ".join(map(str, [e, j] + [
                sum(1 << w for w in g[v]) for v in range(e)])))
    with TemporaryDirectory(prefix="ambient_rows_") as tmp:
        src, exe = Path(tmp) / "c.cpp", Path(tmp) / "c"
        src.write_text(cpp)
        subprocess.run([cc, "-O3", "-std=c++17", str(src), "-o", str(exe)], check=True)
        print("Counts: independent prefixes, order>=10 patterns, structural survivors, "
              "internally resistant, all owned ambient rows feasible, cover feasible", flush=True)
        subprocess.run([str(exe)], input="\n".join(data)+"\n", text=True,
                       timeout=277, check=True)
else:
    print("No native compiler; no new cells exhausted.")
```
