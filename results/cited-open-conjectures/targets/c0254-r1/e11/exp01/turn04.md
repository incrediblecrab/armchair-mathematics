```python
from functools import cache
from math import comb
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

# This run generates and tests the arms in one process; it needs no earlier files.
@cache
def labeled(h):
    if not any(h):
        return 1
    d = max(i + 1 for i, x in enumerate(h) if x)
    a = list(h)
    a[d - 1] -= 1
    total = 0
    for z in range(min(d, a[2]) + 1):
        for y in range(min(d - z, a[1]) + 1):
            x = d - z - y
            if x <= a[0]:
                total += (comb(a[2], z) * comb(a[1], y) * comb(a[0], x)
                          * labeled((a[0]-x+y, a[1]-y+z, a[2]-z)))
    return total

@cache
def connected(n, arm):
    return labeled((0, int(arm), n-int(arm))) - sum(
        comb(n-1, k-1) * connected(k, arm) * labeled((0, 0, n-k))
        for k in range(1, n))

mass = [0 if n < 4 else connected(n, bool(n % 2)) * (n if n % 2 else 1)
        for n in range(18)]

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <vector>
#ifdef __BMI2__
#include <immintrin.h>
#endif
using namespace std;
using U=uint32_t; using W=uint64_t; using Wide=unsigned __int128;
constexpr int N=18;
using Row=array<U,N>; using E=pair<int,int>;
U b(int i){return U(1)<<i;}
int low(U x){return __builtin_ctz(x);}
int pc(U x){return __builtin_popcount(x);}
U pack(U x,U s){
#ifdef __BMI2__
    return _pext_u32(x,s);
#else
    U r=0,j=1;while(s){U t=s&-s;if(x&t)r|=j;s-=t;j<<=1;}return r;
#endif
}
string dec(Wide x){string s;do{s+=char('0'+x%10);x/=10;}while(x);reverse(s.begin(),s.end());return s;}
const char* expected[N]={MASS_STRINGS};
struct G{
    int n=0;Row a{};
    void add(int u,int v){assert(u!=v&&!(a[u]&b(v)));a[u]|=b(v);a[v]|=b(u);}
    void del(int u,int v){assert(a[u]&b(v));a[u]^=b(v);a[v]^=b(u);}
    int sub(E e){auto [u,v]=e;int r=n++;del(u,v);add(u,r);add(v,r);return r;}
    vector<E> edges()const{vector<E> es;for(int u=0;u<n;u++)for(int v=u+1;v<n;v++)
        if(a[u]&b(v))es.emplace_back(u,v);return es;}
};
struct Part{int k=0;Row c{};};
struct Canon{
    const G& g;bool save;string best;vector<Row> labs;
    void rec(Part p,U active){
        U q[4*N];int l=0,h=1;q[0]=active;
        while(l<h&&p.k<g.n){
            U s=q[l++],one=0,two=0,three=0;
            while(s){U a=g.a[low(s)];s&=s-1;three|=two&a;two|=one&a;one|=a;}
            U f[4]={~one,one&~two,two&~three,three};
            int old=p.k;
            for(int i=0;i<old;i++){
                U c=p.c[i];if(!(c&(c-1)))continue;
                U t[4];int m=0;for(U a:f)if(a&c)t[m++]=a&c;
                if(m<2)continue;
                q[h++]=p.c[i]=t[0];
                for(int j=1;j<m;j++)q[h++]=p.c[p.k++]=t[j];
            }
        }
        if(p.k==g.n){
            Row ord{},pos{};for(int i=0;i<g.n;i++){ord[i]=low(p.c[i]);pos[ord[i]]=i;}
            string key;key.reserve(3*g.n);
            for(int i=0;i<g.n;i++){
                U a=0;for(U s=g.a[ord[i]];s;s&=s-1)a|=b(pos[low(s)]);
                key+=char(a>>16);key+=char(a>>8);key+=char(a);
            }
            if(best.empty()||key<best){best=key;if(save)labs.clear();}
            if(save&&key==best)labs.push_back(ord);
            return;
        }
        int j=-1,m=N+1;for(int i=0;i<p.k;i++){int t=pc(p.c[i]);if(t>1&&t<m){m=t;j=i;}}
        for(U s=p.c[j];s;s&=s-1){
            U v=s&-s;Part z=p;z.c[j]=v;z.c[z.k++]=p.c[j]^v;rec(z,v);
        }
    }
    Canon(const G& gg,bool keep):g(gg),save(keep){
        Part p;p.c[p.k++]=b(g.n)-1;rec(p,p.c[0]);
    }
    vector<E> reps()const{
        assert(!labs.empty());Row pos{};for(int i=0;i<g.n;i++)pos[labs[0][i]]=i;
        vector<E> out;for(auto [u,v]:g.edges()){
            bool first=true;for(const Row& o:labs){
                int x=o[pos[u]],y=o[pos[v]];if(x>y)swap(x,y);
                if(E(x,y)<E(u,v)){first=false;break;}
            }
            if(first)out.emplace_back(u,v);
        }
        return out;
    }
};
G unite(const G& a,const G& d){
    G c=a;c.n+=d.n;for(auto [x,y]:d.edges())c.add(x+a.n,y+a.n);return c;
}
G caps[2];U capmask[2][2]{};
void makecaps(){
    G g;g.n=6;for(int i=0;i<3;i++)for(int j=3;j<6;j++)g.add(i,j);
    g.sub({0,3});caps[0]=g;G r=unite(g,g);r.n++;r.add(6,14);r.add(13,14);caps[1]=r;
    for(int k=0;k<2;k++){
        const G& c=caps[k];int cnt[2]{};
        for(U m=0;m<b(c.n);m++){
            bool ok=true;int same=bool(m&b(c.n-1));
            for(int i=0;i<c.n;i++)
                if(pc(c.a[i]&((m&b(i))?m:~m))+(i==c.n-1&&same)>1){ok=false;break;}
            if(!ok)continue;
            int d=2*pc(m)-c.n;
            assert(k?(d==(same?-1:1)):(!same&&d==-1));
            capmask[k][same]=m;cnt[same]++;
        }
        assert(cnt[0]==(k?4:2)&&cnt[1]==(k?4:0));
        cout<<"cap "<<k<<" multiplicities O,S "<<cnt[0]<<" "<<cnt[1]<<endl;
    }
}
struct Triple{U verts,repair;};
W counts[2][4],norbits,ncert,holes;
struct Scan{
    const G& g;int n,p;vector<E> es;int id[N][N]{},ord[N],lim[N];
    U dep[N],tab[N][512],live=0,pnb[26],found[26]{};
    W adj[26][2][34];
    Scan(const G& gg,const vector<E>& reps):g(gg),n(g.n),p(n-1),es(g.edges()){
        for(int i=0;i<int(es.size());i++){
            auto [u,v]=es[i];id[u][v]=id[v][u]=i;pnb[i]=g.a[p];
            if(p==u)pnb[i]^=b(v);if(p==v)pnb[i]^=b(u);
        }
        for(auto [u,v]:reps){
            int i=id[u][v];live|=b(i);
            for(int k=0;k<2;k++){
                const G& c=caps[k];W* a=adj[i][k];int nt=n+1+c.n,cp=nt-1;
                for(int j=0;j<n;j++)a[j]=g.a[j];
                a[u]=(a[u]^b(v))|b(n);a[v]=(a[v]^b(u))|b(n);
                a[n]=b(u)|b(v)|(W(1)<<nt);
                for(int j=0;j<c.n;j++)a[n+1+j]=W(c.a[j])<<(n+1);
                a[p]|=W(1)<<cp;a[cp]|=b(p);
            }
        }
        vector<Triple> ts;
        for(int v=0;v<n;v++)for(U s=g.a[v];s;s&=s-1)
            for(U t=s&(s-1);t;t&=t-1){
                int x=low(s),y=low(t);
                ts.push_back({b(x)|b(v)|b(y),b(id[v][x])|b(id[v][y])});
            }
        U used=0;
        for(int k=0;k<n;k++){
            int score[N]{};
            for(auto t:ts){
                U free=t.verts&~used;
                if(pc(free)==1)score[low(free)]+=100;
                if(pc(free)==2){score[low(free)]++;score[low(free&(free-1))]++;}
            }
            int v=p;
            if(k){int top=-1;for(int j=0;j<n;j++)if(!(used&b(j))&&score[j]>top){v=j;top=score[j];}}
            ord[k]=v;U prev=used;used|=b(v);vector<Triple> fresh;U deps=0;
            for(auto t:ts)if((t.verts&b(v))&&!(t.verts&~used)){
                t.verts&=prev;fresh.push_back(t);deps|=t.verts;
            }
            dep[k]=deps;assert(pc(deps)<=9);lim[k]=b(pc(deps))-1;
            fill(tab[k],tab[k]+lim[k]+1,live);
            for(auto t:fresh){
                U pair=pack(t.verts,deps),free=lim[k]^pair;
                for(U s=free;;s=(s-1)&free){tab[k][pair|s]&=t.repair;if(!s)break;}
            }
        }
        dfs(1,b(p),live,1);
        for(auto [u,v]:reps){
            int i=id[u][v];norbits++;
            for(int k=0;k<2;k++){
                int f=(found[i]>>(2*k))&3;counts[k][f]++;
                if(!f && holes++<20){
                    cout<<"HOLE cap="<<k<<" edge="<<u<<","<<v<<" port="<<p<<" rows";
                    for(int j=0;j<n;j++)cout<<" "<<g.a[j];cout<<endl;
                }
            }
        }
    }
    // Independently check each claimed positive state on the expanded, uncompressed arm.
    void check(int i,int k,int rel,U core,bool flip,int rootblack){
        int nt=n+1+caps[k].n;
        W m=core|(W(capmask[k][rel])<<(n+1));
        if(flip)m^=(W(1)<<nt)-1;
        assert(2*__builtin_popcountll(m)-nt==-1&&bool(m&b(n))==rootblack);
        m|=W(1)<<nt;
        for(int j=0;j<nt;j++)
            assert(__builtin_popcountll(adj[i][k][j]&((m&(W(1)<<j))?m:~m))<=1);
        ncert++;
    }
    void dfs(int k,U m,U eligible,int blacks){
        eligible&=live;
        if(!eligible||blacks>(n+3)/2||blacks+n-k<(n-3)/2)return;
        if(k<n){
            U x=pack(m,dep[k]);
            dfs(k+1,m,eligible&tab[k][lim[k]^x],blacks);
            dfs(k+1,m|b(ord[k]),eligible&tab[k][x],blacks+1);return;
        }
        // Eligible edges hit every old monochromatic triple in one of its two edges.
        for(U s=eligible;s;s&=s-1){
            int i=low(s);auto [u,v]=es[i];
            for(int h=0;h<2;h++){
                int C=2*blacks-n+2*h-1;if(abs(C)>2)continue;
                U same=h?m:~m;bool su=same&b(u),sv=same&b(v);
                int rd=int(su)+int(sv);if(rd>1)continue;
                if(su&&(same&g.a[u]&~b(v)))continue;
                if(sv&&(same&g.a[v]&~b(u)))continue;
                bool pf=!(pnb[i]&m)&&!(h&&(p==u||p==v));
                auto record=[&](int cap,int rel,int D){
                    if(abs(D)!=1)return;
                    bool flip=D==1;int rb=h^int(flip);
                    U f=b(2*cap+rb);if(rd+rb>1||(found[i]&f))return;
                    check(i,cap,rel,m|(U(h)<<n),flip,rb);found[i]|=f;
                };
                record(0,0,C-1);record(1,0,C+1);if(pf)record(1,1,C-1);
            }
            if(found[i]==15)live&=~b(i);
        }
    }
};
vector<G> K[N],A[N];
int main(){
    makecaps();W fact=1;
    for(int n=1;n<=17;n++){
        fact*=n;if(n<4)continue;Wide mass=0;set<string> keys;
        if(!(n%2)){
            auto emit=[&](G c){assert(c.n==n);if(keys.insert(Canon(c,false).best).second)K[n].push_back(c);};
            if(n==4){G c;c.n=4;for(int i=0;i<4;i++)for(int j=0;j<i;j++)c.add(i,j);emit(c);}
            for(const G& g:K[n-2]){
                auto es=g.edges(),rep=Canon(g,true).reps();
                for(auto e:rep)for(auto f:es)if(f!=e){
                    if(f<e&&binary_search(rep.begin(),rep.end(),f))continue;
                    G c=g;int x=c.sub(e),y=c.sub(f);c.add(x,y);emit(c);
                }
            }
            for(const G& g:K[n-4])for(auto [u,v]:g.edges()){
                G c=g;int x=c.n;c.n+=4;c.del(u,v);c.add(u,x);c.add(v,x+3);
                for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)if(i||j!=3)c.add(x+i,x+j);emit(c);
            }
            for(int i=5;i<=n-i;i+=2)for(const G& a:A[i])for(const G& d:A[n-i]){
                G c=unite(a,d);c.add(i-1,n-1);emit(c);
            }
            for(const G& g:K[n])mass+=fact/Canon(g,true).labs.size();
            assert(dec(mass)==expected[n]);cout<<"kernel "<<n<<" "<<K[n].size()<<endl;
        }else{
            for(const G& g:K[n-1])for(auto e:Canon(g,true).reps()){
                G c=g;c.sub(e);A[n].push_back(c);
            }
            for(const G& g:A[n-2]){
                G c=g;int p=g.n-1,x=low(g.a[p]);
                c.n+=2;c.del(p,x);c.add(x,p+1);c.add(p,p+1);c.add(p,p+2);c.add(p+1,p+2);A[n].push_back(c);
            }
            for(const G& g:A[n-4]){
                G c=g;int x=c.n;c.n+=4;c.add(x-1,x);
                for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)if(i||j!=3)c.add(x+i,x+j);
                A[n].push_back(c);
            }
            for(auto& row:counts)fill(row,row+4,0);norbits=ncert=holes=0;int done=0;
            for(const G& g:A[n]){
                U reach=1;for(int j=0;j<n;j++){
                    assert(pc(g.a[j])==3-(j==n-1)&&!(g.a[j]&b(j)));
                    for(int v=0;v<n;v++)if(reach&b(v))reach|=g.a[v];
                }
                assert(reach==b(n)-1);
                Canon aut(g,true);assert(keys.insert(aut.best).second);
                assert(fact%aut.labs.size()==0);mass+=fact/aut.labs.size();
                Scan test(g,aut.reps());
                if(++done%16384==0)cout<<"progress "<<n<<" "<<done<<" "<<norbits<<" "<<holes<<endl;
            }
            assert(dec(mass)==expected[n]);
            cout<<"RESULT "<<n<<" arms "<<done<<" edge-orbits "<<norbits<<" L/R:";
            W check=0;for(auto& row:counts){assert(row[0]+row[1]+row[2]+row[3]==norbits);
                for(int f:{1,2,3,0})cout<<" "<<row[f];check+=row[1]+row[2]+2*row[3];}
            assert(check==ncert);cout<<" expanded-witnesses "<<ncert<<" labeled-mass "<<dec(mass)<<endl;
        }
    }
}
'''.replace("MASS_STRINGS", ",".join(f'"{x}"' for x in mass))

with TemporaryDirectory() as d:
    p = Path(d)
    (p / "census.cpp").write_text(src)
    run(["c++", "-std=c++17", "-O3", "-march=native", "census.cpp", "-o", "census"],
        cwd=p, check=True)
    run([str(p / "census")], cwd=p, check=True)
```
