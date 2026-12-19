```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, time, zlib, base64, json

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <unordered_map>
#include <vector>
using namespace std;
using U=unsigned;
int pc(U x){return __builtin_popcount(x);}
int lb(U x){return __builtin_ctz(x);}
struct G{
    int n=0; array<U,16>a{};
    void flip(int x,int y){a[x]^=1u<<y;a[y]^=1u<<x;}
    vector<pair<int,int>> edges()const{
        vector<pair<int,int>> e;
        for(int i=0;i<n;i++)for(U b=a[i]&~((2u<<i)-1);b;b&=b-1)e.emplace_back(i,lb(b));
        return e;
    }
};
using Keys=array<uint64_t,16>;
struct Item{G g;Keys k;};
uint64_t mix(uint64_t a,uint64_t b){return (a^b)*1099511628211ULL;}
bool keys(const G&g,Keys&k){
    for(int v=0;v<g.n;v++){
        U seen=1u<<v,fringe=seen;
        uint64_t h=1;
        while(fringe){
            U nx=0;int in=0,pr=0;
            for(U b=fringe;b;b&=b-1){
                U q=g.a[lb(b)];nx|=q;in+=pc(q&fringe);pr+=pc(q&(seen^fringe));
            }
            h=mix(h,pc(fringe)+32*in+2048*pr);
            fringe=nx&~seen;seen|=fringe;
        }
        if(pc(seen)!=g.n)return false;
        k[v]=h;
    }
    return true;
}
bool iso(const G&g,const G&f,array<U,16> c,U left){
    if(!left)return true;
    int x=-1,m=100;
    for(U q=left;q;q&=q-1){int i=lb(q),j=pc(c[i]);if(j<m){m=j;x=i;}}
    if(!m)return false;
    left^=1u<<x;
    for(U q=c[x];q;q&=q-1){
        int y=lb(q);auto d=c;bool ok=true;
        for(U b=left;b;b&=b-1){
            int i=lb(b);d[i]&=(g.a[x]>>i&1)?f.a[y]:~(f.a[y]|(1u<<y));
            if(!d[i]){ok=false;break;}
        }
        if(ok && iso(g,f,d,left))return true;
    }
    return false;
}
vector<Item> bases[17];
unordered_map<uint64_t,vector<int>> bins[17];
void add(G const&g){
    int n=g.n;
    Keys k{},s;
    if(!keys(g,k))return;
    s=k;sort(s.begin(),s.begin()+n);
    uint64_t h=0;for(int i=0;i<n;i++)h=mix(h,s[i]);
    auto &b=bins[n][h];
    for(int id:b){
        auto &f=bases[n][id];array<U,16> c{};bool ok=true;
        for(int i=0;i<n;i++){
            for(int j=0;j<n;j++)if(k[i]==f.k[j])c[i]|=1u<<j;
            if(!c[i]){ok=false;break;}
        }
        if(ok && iso(g,f.g,c,(1u<<n)-1))return;
    }
    b.push_back(bases[n].size());bases[n].push_back({g,k});
}
void census(){
    int target[]={0,0,1,2,5,19,85,509,4060};
    G k;k.n=4;for(int i=0;i<4;i++)k.a[i]=15^(1u<<i);add(k);
    for(int n=6;n<=16;n+=2){
        for(auto &t:bases[n-2]){
            auto E=t.g.edges();
            for(unsigned i=0;i<E.size();i++)for(unsigned j=0;j<i;j++){
                auto [a,b]=E[i];auto [c,d]=E[j];G g=t.g;g.n=n;
                int x=n-2,y=n-1;
                g.flip(a,b);g.flip(c,d);g.flip(x,a);g.flip(x,b);
                g.flip(y,c);g.flip(y,d);g.flip(x,y);add(g);
            }
        }
        for(auto&t:bases[n-4])for(auto [a,b]:t.g.edges()){
            G g=t.g;g.n=n;int x=n-4,y=n-3,z=n-2,v=n-1;
            g.flip(a,b);g.flip(a,x);g.flip(x,y);g.flip(x,z);g.flip(y,z);
            g.flip(y,v);g.flip(z,v);g.flip(v,b);add(g);
        }
        for(size_t id=0;id<bases[n].size() && int(bases[n].size())<target[n/2];id++){
            G g=bases[n][id].g;auto E=g.edges();
            for(unsigned i=0;i<E.size();i++)for(unsigned j=0;j<i;j++){
                auto [a,b]=E[i];auto [c,d]=E[j];if(a==c||a==d||b==c||b==d)continue;
                for(int rep=0;rep<2;rep++,swap(c,d)){
                    if((g.a[a]>>c&1)||(g.a[b]>>d&1))continue;
                    G f=g;f.flip(a,b);f.flip(c,d);f.flip(a,c);f.flip(b,d);add(f);
                }
            }
        }
        assert(int(bases[n].size())==target[n/2]);
    }
}
using T=array<uint64_t,92>;
struct Row{T t;array<int,3> rep;};
vector<Row> minima;
bool incl(const T&a,const T&b){
    for(int i=0;i<92;i++)if(a[i]&~b[i])return false;
    return true;
}
int card(const T&t){int s=0;for(auto u:t)s+=__builtin_popcountll(u);return s;}
void insert(T const&t,array<int,3> r){
    for(auto &m:minima)if(incl(m.t,t))return;
    minima.erase(remove_if(minima.begin(),minima.end(),[&](const Row&m){return incl(t,m.t);}),minima.end());
    minima.push_back({t,r});
}
int idx[4][4][2],pe[6][5832];
void init(){
    int i=0;
    for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int d=0;d<2;d++)
        if(a!=b && ((a!=3&&b!=3)||d))idx[a][b][d]=i++;
    assert(i==18);
    array<int,3> p{0,1,2};i=0;
    do{
        for(int t=0;t<5832;t++){
            array<int,3> z{t/324,t/18%18,t%18};
            pe[i][t]=324*z[p[0]]+18*z[p[1]]+z[p[2]];
        }i++;
    }while(next_permutation(p.begin(),p.end()));
}
U ball[4][16],ms[4],col[16],all,adjp;
int ports[3],ord[16],stamp,seen[32768],len;
T out;
struct Opt{int b,i;};
vector<Opt> opts[32];
void emit(){
    int z[3];
    for(int i=0;i<3;i++){
        int p=ports[i],a=col[p];
        z[i]=a+4*bool(ms[2]&ball[1][p])+8*bool(ms[3]&ball[1][p])+16*bool(ms[3]&ball[2][p]);
    }
    int k=z[0]+32*z[1]+1024*z[2];
    if(seen[k]==stamp)return;
    seen[k]=stamp;
    for(auto x:opts[z[0]])for(auto y:opts[z[1]]){
        if(x.b==3&&y.b==3&&(adjp&1))continue;
        for(auto zz:opts[z[2]]){
            if(zz.b==3&&((x.b==3&&(adjp&2))||(y.b==3&&(adjp&4))))continue;
            int bit=324*x.i+18*y.i+zz.i;
            out[bit>>6]|=1ULL<<(bit&63);
        }
    }
}
void dfs(int i){
    if(i==len){emit();return;}
    int v=ord[i];U b=1u<<v;
    for(int c=0;c<4;c++){
        if(ms[c]&ball[max(1,c)][v])continue;
        ms[c]^=b;col[v]=c;dfs(i+1);ms[c]^=b;
    }
}
bool profile(const G&g,int v){
    U ps=g.a[v];
    for(int i=0;i<3;i++,ps&=ps-1)ports[i]=lb(ps);
    all=((1u<<g.n)-1)^(1u<<v);len=g.n-1;
    U reach=1u<<ports[0];
    for(;;){
        U z=reach;
        for(U b=reach;b;b&=b-1)z|=g.a[lb(b)]&all;
        if(z==reach)break;
        reach=z;
    }
    if(reach!=all)return false;
    for(int i=0;i<g.n;i++){
        ball[0][i]=1u<<i;
        for(int r=1;r<=3;r++){
            U z=ball[r-1][i];
            for(U b=z;b;b&=b-1)z|=g.a[lb(b)]&all;
            ball[r][i]=z;
        }
    }
    adjp=0;int h=0;
    for(int i=0;i<3;i++)for(int j=i+1;j<3;j++,h++)if(g.a[ports[i]]>>ports[j]&1)adjp|=1u<<h;
    U done=0;
    for(int i=0;i<len;i++){
        int bs=-1,bv=-1;
        for(U b=all&~done;b;b&=b-1){
            int u=lb(b),s=100*pc(done&ball[1][u])+10*pc(done&ball[2][u])+pc(done&ball[3][u]);
            if(s>bs){bs=s;bv=u;}
        }
        ord[i]=bv;done|=1u<<bv;
    }
    ++stamp;out.fill(0);dfs(0);
    return true;
}
void print_reps(){
    vector<array<int,3>> done;
    for(auto&m:minima){
        auto key=m.rep;auto [n,id,v]=key;
        if(find(done.begin(),done.end(),key)!=done.end())continue;
        done.push_back(key);
        auto &g=bases[n][id].g;
        printf("REP %d %d",n,v);
        for(int i=0;i<n;i++)printf(" %u",g.a[i]);
        puts("");
    }
    puts("END");
}
int main(){
    setvbuf(stdout,nullptr,_IOLBF,0);
    init();
    for(int z=0;z<32;z++){
        int a=z%4;
        for(int b=0;b<4;b++)if(a!=b&&!(b==2&&(z&4))&&!(b==3&&(z&16))){
            int d=(b==3||bool(z&8));
            if(a==3&&!d)continue;
            opts[z].push_back({b,idx[a][b][d]});
        }
    }
    census();
    int total=0,dis=0;
    for(int n=4;n<=16;n+=2){
        for(int j=0;j<int(bases[n].size());j++){
            auto &g=bases[n][j].g;
            for(int v=0;v<n;v++){
                if(!profile(g,v)){dis++;continue;}
                total++;
                if(n<=6&&v==0)printf("control %d %d %d\n",n,j,card(out));
                bool dom=false;for(auto&m:minima)if(incl(m.t,out)){dom=true;break;}
                if(dom)continue;
                for(int k=0;k<6;k++){
                    T t{};
                    for(int i=0;i<92;i++)for(uint64_t b=out[i];b;b&=b-1){
                        int e=pe[k][64*i+__builtin_ctzll(b)];
                        t[e>>6]|=1ULL<<(e&63);
                    }
                    insert(t,{n,j,v});
                }
            }
            if(n==16&&j%1000==999)printf("progress %d/4060 minima %zu\n",j+1,minima.size());
        }
        printf("order %d bases %zu connected cumulative %d disconnected %d ordered minima %zu\n",
               n,bases[n].size(),total,dis,minima.size());
        if(n>=12)print_reps();
    }
    assert(total==72892&&dis==460);
}
'''
with TemporaryDirectory(dir=".") as d:
    w=Path(d).resolve()
    (w/"search.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","-march=native",str(w/"search.cpp"),"-o",str(w/"search")],check=True)
    t=time.monotonic()
    try:
        p=subprocess.run([str(w/"search")],capture_output=True,timeout=275)
        raw=p.stdout.decode()
        print(p.stderr.decode(),"exit",p.returncode)
    except subprocess.TimeoutExpired as e:
        raw=(e.stdout or b"").decode()
        print("TIME LIMIT")
    chunk=[];last=[]
    for line in raw.splitlines():
        if line.startswith("REP "): chunk.append(list(map(int,line.split()[1:])))
        elif line=="END": last,chunk=chunk,[]
        else: print(line)
    print("Final complete orbit representatives:",len(last))
    print("zlib/base85 JSON [base order,deleted vertex,adjacency bit masks...]:",
          base64.b85encode(zlib.compress(json.dumps(last,separators=(",",":")).encode(),9)).decode())
    print("seconds",round(time.monotonic()-t,2))
```
