```python
from pathlib import Path
from time import monotonic
import subprocess

w = Path("ht26-tl2xahkp").resolve()
assert (w / "tri14.bin").is_file()
src = r'''
#define HT26_LIBRARY
#include "kernel.cpp"
#include <iomanip>
#include <sstream>

static int bits[256],low3[256],palette[8],reach8[6][256],mid1[8][8],last2[8][8],first2[8][8];
static void init8(){
    for(int z=0;z<256;++z){
        bits[z]=pc(z);int q=z;
        while(pc(q)>3)q^=q&-q;
        low3[z]=q;
    }
    for(int i=0;i<8;++i)palette[i]=((7<<i)|(7>>(8-i)))&255;
    for(int i=0;i<8;++i)for(int j=0;j<8;++j){
        int a=palette[i],b=palette[j],h=pc(a&b);
        bool ok[6]={h==0,h>=1,h<=2,h==3,h==2,h==1};
        for(int t=0;t<6;++t)if(ok[t])reach8[t][1<<i]|=1<<j;
        mid1[i][j]=low3[255&~(a|b)];
        int want=a&~b,extra=255&~(a|b);
        while(pc(want)<3 && extra){int q=extra&-extra;extra-=q;want|=q;}
        last2[i][j]=want;
        first2[i][j]=low3[255&~(a|want)];
    }
    for(int t=0;t<6;++t)for(int z=1;z<256;++z)
        reach8[t][z]=reach8[t][z&-z]|reach8[t][z&(z-1)];
}
struct Primal {
    const Setup& K;
    int adj[26][3]{},idx[26][3]{},deg[26]{};
    vector<U> two[48],three[48];
    Primal(const Setup& k):K(k){
        for(int e=0;e<K.m;++e){
            int a=K.primal[e][0],b=K.primal[e][1];
            idx[a][deg[a]]=idx[b][deg[b]]=e;
            adj[a][deg[a]++]=b;adj[b][deg[b]++]=a;
        }
        for(int e=0;e<K.m;++e){
            int a=K.primal[e][0],b=K.primal[e][1];
            for(int i=0;i<3;++i)for(int j=0;j<3;++j){
                int c=adj[a][i],d=adj[b][j];
                if(c==b || d==a)continue;
                U z=one(idx[a][i])|one(idx[b][j]);
                if(c==d)two[e].push_back(z);
                else for(int l=0;l<3;++l)if(adj[c][l]==d)three[e].push_back(z|one(idx[c][l]));
            }
        }
    }
    int bound(int e,U S,U T)const{
        bool dbl=T&one(e);
        for(U z:two[e]){
            if(dbl ? !(z&(S|T)) : (!(z&T) && pc(z&S)==1))return 2;
        }
        if(!dbl)for(U z:three[e])if(!(z&(S|T)))return 2;
        return 3;
    }
};
struct Query {
    const Primal& P;
    const Setup& K;
    U S,T; int e,upper,a,b;
    B tp[48]{};
    int steps=0,budget=150;
    array<B,26> solution{};
    Query(const Primal&p,U s,U t):P(p),K(p.K),S(s),T(t){
        e=ix(s|t);
        a=K.primal[e][0];b=K.primal[e][1];
        upper=P.bound(e,s,t);
        for(U q=s;q;q&=q-1)tp[ix(q)]=1;
        for(U q=t;q;q&=q-1)tp[ix(q)]=2;
        tp[e]=(t&one(e))?(upper==3?0:5):(upper==3?3:4);
    }
    bool search(array<B,26> dom,unsigned q){
        if(++steps>budget)return false;
        while(q){
            int u=__builtin_ctz(q);q&=q-1;
            for(int j=0;j<3;++j){
                int v=P.adj[u][j],ed=P.idx[u][j];
                int cur=dom[v],z=cur&reach8[tp[ed]][dom[u]];
                if(z==cur)continue;
                if(!z)return false;
                dom[v]=z;q|=1U<<v;
            }
        }
        int v=-1,best=9;
        for(int i=0;i<K.k;++i){
            int h=bits[dom[i]];
            if(h>1 && h<best){best=h;v=i;if(h==2)break;}
        }
        if(v<0){solution=dom;return true;}
        for(int z=dom[v];z && steps<budget;z&=z-1){
            dom[v]=z&-z;
            if(search(dom,1U<<v))return true;
        }
        return false;
    }
    bool solve(){
        array<B,26> dom;dom.fill(255);
        dom[a]=1;
        // Reflection around color-position zero preserves every relation.
        dom[b]=reach8[tp[e]][1]&31;
        assert(dom[b]);
        return search(dom,(1U<<a)|(1U<<b));
    }
    U verify(bool show=false)const{
        int color[26]{},pos[26]{},next=K.k,x=-1,u=-1,v=-1;
        for(int i=0;i<K.k;++i){
            assert(bits[solution[i]]==1);pos[i]=ix(solution[i]);color[i]=palette[pos[i]];
        }
        for(int f=0;f<K.m;++f){
            int i=K.primal[f][0],j=K.primal[f][1],l=pos[i],r=pos[j];
            if(S&one(f)){
                int y=next++;color[y]=mid1[l][r];
                assert(!(color[y]&(color[i]|color[j])));
                if(f==e){x=y;u=i;v=j;}
            }else if(T&one(f)){
                int y=next++,z=next++;
                color[z]=last2[l][r];color[y]=first2[l][r];
                assert(!(color[y]&color[i]) && !(color[y]&color[z]) && !(color[z]&color[j]));
                if(f==e){x=y;u=i;v=z;}
            }else assert(!(color[i]&color[j]));
        }
        assert(next==26 && x>=K.k);
        for(int c:color)assert(bits[c]==3);
        assert(bits[color[u]&color[v]]==upper && bits[255&~(color[u]|color[v])]==2+upper);
        U h=0;
        for(int c:color)h=257*h+c;
        if(show){
            cout<<" x="<<x<<" uv="<<u<<","<<v<<" p="<<upper<<"/8 edges=";
            for(auto [i,j]:K.edges(S,T))cout<<i<<"-"<<j<<",";
            cout<<" full_vertex_palettes_hex="<<hex;
            for(int c:color)cout<<c<<",";
            cout<<dec<<endl;
        }
        return h;
    }
};
struct Miss{uint32_t id,pad;U s,t;};
int main(int argc,char**argv){
    assert(argc==6);
    init8();int d=atoi(argv[1]),lo=atoi(argv[2]),hi=atoi(argv[3]),budget=atoi(argv[4]);
    double maxsec=atof(argv[5]);int n=15-d/2;
    ifstream f(filename(n),ios::binary);assert(f);f.seekg((long long)lo*sizeof(Tri));
    string tag="batch"+to_string(d)+"_"+to_string(lo);
    ofstream mf(tag+".miss",ios::binary);assert(mf);
    U hist[4]{},miss=0,cap=0,nodes=0,digest=0;
    auto start=chrono::steady_clock::now();
    auto sec=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    int id=lo;Tri g;
    for(;id<hi && sec()<maxsec && f.read((char*)&g,sizeof g);++id){
        int n3=count_if(g.d,g.d+n,[](int z){return z==3;});
        if(n3>2*d || 2*d>2*n+n3)continue;
        Setup K(g);Primal P(K);
        K.enumerate(d,[&](U s,U t){
            Query Q(P,s,t);Q.budget=budget;
            if(Q.solve()){
                digest+=Q.verify();
                ++hist[Q.upper];
            }else{
                Miss r{uint32_t(id),0,s,t};mf.write((const char*)&r,sizeof r);
                ++miss;cap+=Q.steps>=budget;
            }
            nodes+=Q.steps;
        });
    }
    mf.close();assert(mf);
    ostringstream out;
    out<<d<<" "<<lo<<" "<<id<<" "<<hist[2]<<" "<<hist[3]<<" "<<miss<<" "<<cap
       <<" "<<nodes<<" "<<digest<<" "<<fixed<<setprecision(3)<<sec();
    ofstream meta(tag+".stats");meta<<out.str()<<endl;assert(meta);
    cout<<"d lo hi n(2/8) n(3/8) miss budget_hits search_nodes cert_hash seconds: "<<out.str()<<endl;
}
'''
(w / "circle.cpp").write_text(src)
subprocess.run(["g++", "-std=c++17", "-O3", "circle.cpp", "-o", "circle"], cwd=w, check=True)
start = monotonic()
for d, hi, sec in ((8, 1249, 64), (6, 7595, 65), (4, 49566, 65), (2, 339722, 65)):
    subprocess.run(["./circle", str(d), "0", str(hi), "96", str(sec)], cwd=w,
                   check=True, timeout=sec+12)
print("Elapsed", round(monotonic()-start, 1))
```
