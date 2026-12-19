```python
from pathlib import Path
from tempfile import TemporaryDirectory
import itertools, subprocess, base64, zlib, time
from collections import Counter
import networkx as nx

# Compute intersections as sufficient tables for whole groups of fragments.
# A pessimistic advertised D count of 1 may stand for an actual count of 0.
src = r'''
#include <bits/stdc++.h>
using namespace std;
using U=unsigned;
int pop(U q){return __builtin_popcount(q);}
int lo(U q){return __builtin_ctz(q);}
struct G{
    int n; array<U,16>a{};
    void f(int i,int j){a[i]^=1u<<j;a[j]^=1u<<i;}
    vector<pair<int,int>> edges()const{
        vector<pair<int,int>> e;for(int i=0;i<n;i++)for(U b=a[i]&~((2u<<i)-1);b;b&=b-1)e.emplace_back(i,lo(b));return e;
    }
};
using K=array<uint64_t,16>;
struct Node{G g;K k;};
vector<Node> lib[17];
unordered_map<uint64_t,vector<int>> buckets[17];
bool iso(const G&g,const G&h,array<U,16> c,U left){
    if(!left)return true;
    int x=-1,m=32;for(U b=left;b;b&=b-1){int i=lo(b);if(pop(c[i])<m)m=pop(c[x=i]);}
    left^=1u<<x;
    for(U q=c[x];q;q&=q-1){int y=lo(q);auto d=c;bool ok=true;
        for(U b=left;b;b&=b-1){int i=lo(b);d[i]&=(g.a[x]>>i&1)?h.a[y]:~(h.a[y]|(1u<<y));if(!d[i]){ok=false;break;}}
        if(ok&&iso(g,h,d,left))return true;
    }return false;
}
void add(G const&g){
    K k{},s;uint64_t mul=1099511628211ULL;
    for(int i=0;i<g.n;i++){
        U seen=1u<<i,layer=seen;uint64_t h=1;
        while(layer){U nx=0;int a=0,b=0;
            for(U q=layer;q;q&=q-1){U t=g.a[lo(q)];nx|=t;a+=pop(t&layer);b+=pop(t&(seen^layer));}
            h=(h^(pop(layer)+32*a+2048*b))*mul;layer=nx&~seen;seen|=layer;
        }if(pop(seen)!=g.n)return;k[i]=h;
    }
    s=k;sort(s.begin(),s.begin()+g.n);uint64_t h=0;for(int i=0;i<g.n;i++)h=(h^s[i])*mul;
    auto& ids=buckets[g.n][h];auto& l=lib[g.n];
    for(int id:ids){auto&t=l[id];array<U,16> c{};
        for(int i=0;i<g.n;i++)for(int j=0;j<g.n;j++)if(k[i]==t.k[j])c[i]|=1u<<j;
        if(iso(g,t.g,c,(1u<<g.n)-1))return;
    }ids.push_back(l.size());l.push_back({g,k});
}
void gen(){
    G g{4};for(int i=0;i<4;i++)g.a[i]=15^(1u<<i);add(g);
    int target[]={0,0,1,2,5,19,85,509,4060};
    for(int n=6;n<=16;n+=2){
        for(auto&t:lib[n-2]){auto e=t.g.edges();
            for(int i=0;i<int(e.size());i++)for(int j=0;j<i;j++){
                auto [a,b]=e[i];auto[c,d]=e[j];G z=t.g;z.n=n;int x=n-2,y=n-1;
                z.f(a,b);z.f(c,d);z.f(a,x);z.f(b,x);z.f(c,y);z.f(d,y);z.f(x,y);add(z);
            }
        }
        for(auto&t:lib[n-4])for(auto[a,b]:t.g.edges()){
            G z=t.g;z.n=n;int x=n-4,y=n-3,k=n-2,v=n-1;
            z.f(a,b);z.f(a,x);z.f(x,y);z.f(x,k);z.f(y,k);z.f(y,v);z.f(k,v);z.f(v,b);add(z);
        }
        for(int j=0;j<int(lib[n].size())&&int(lib[n].size())<target[n/2];j++){
            G z=lib[n][j].g;auto e=z.edges();
            for(int i=0;i<int(e.size());i++)for(int k=0;k<i;k++){auto[a,b]=e[i];auto[c,d]=e[k];
                if(a==c||a==d||b==c||b==d)continue;
                for(int r=0;r<2;r++,swap(c,d)){if(z.a[a]>>c&1||z.a[b]>>d&1)continue;
                    G f=z;f.f(a,b);f.f(c,d);f.f(a,c);f.f(b,d);add(f);}
            }
        }assert(int(lib[n].size())==target[n/2]);
    }
}
using T=array<uint64_t,92>;
T bits;
int idx[4][4][2],pe[6][5832],P[6][3],permAdj[6][8],recs[18][3];
struct Op{int b,r;};
vector<Op> opt[32];
int orderV[16],ports[3],cols[16],seen[32768],stamp,adj,L;
U ball[4][16],masks[4];
void init(){
    int j=0;for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int d=0;d<2;d++)if(a!=b&&((a!=3&&b!=3)||d)){
        idx[a][b][d]=j;recs[j][0]=a;recs[j][1]=b;recs[j++][2]=d;
    }
    for(int t=0;t<32;t++){
        int a=t%4;for(int b=0;b<4;b++)if(a!=b&&!(b==2&&(t&4))&&!(b==3&&(t&16))){
            int d=(b==3||bool(t&8));if(a==3&&!d)continue;
            for(int e=d;e<2;e++)opt[t].push_back({b,idx[a][b][e]});
        }
    }
    array<int,3> p{0,1,2};j=0;int pairidx[3][3]={{-1,0,1},{0,-1,2},{1,2,-1}};
    do{
        for(int i=0;i<3;i++)P[j][i]=p[i];
        for(int t=0;t<5832;t++){int r[]={t/324,t/18%18,t%18};pe[j][t]=324*r[p[0]]+18*r[p[1]]+r[p[2]];}
        for(int k=0;k<8;k++)for(int i=0;i<3;i++)for(int x=i+1;x<3;x++)
            if(k>>pairidx[p[i]][p[x]]&1)permAdj[j][k]|=1<<pairidx[i][x];
        j++;
    }while(next_permutation(p.begin(),p.end()));
}
void dfs(int i){
    if(i<L){int x=orderV[i];U b=1u<<x;for(int c=0;c<4;c++){
        if(masks[c]&ball[max(1,c)][x])continue;
        masks[c]^=b;cols[x]=c;dfs(i+1);masks[c]^=b;
    }return;}
    int z[3];for(int j=0;j<3;j++){int p=ports[j];z[j]=cols[p]+4*bool(masks[2]&ball[1][p])+8*bool(masks[3]&ball[1][p])+16*bool(masks[3]&ball[2][p]);}
    int key=z[0]+32*z[1]+1024*z[2];if(seen[key]==stamp)return;seen[key]=stamp;
    for(auto x:opt[z[0]])for(auto y:opt[z[1]]){
        if(x.b==3&&y.b==3&&(adj&1))continue;
        for(auto t:opt[z[2]]){
            if(t.b==3&&((x.b==3&&(adj&2))||(y.b==3&&(adj&4))))continue;
            int k=324*x.r+18*y.r+t.r;bits[k/64]|=1ULL<<(k%64);
        }
    }
}
bool profile(const G&g,int v){
    U ps=g.a[v];for(int i=0;i<3;i++,ps&=ps-1)ports[i]=lo(ps);
    U all=((1u<<g.n)-1)^(1u<<v),reach=1u<<ports[0];
    for(;;){U z=reach;for(U q=reach;q;q&=q-1)z|=g.a[lo(q)]&all;if(z==reach)break;reach=z;}
    if(reach!=all)return false;
    for(int i=0;i<g.n;i++){
        U z=1u<<i;for(int r=1;r<=3;r++){for(U q=z;q;q&=q-1)z|=g.a[lo(q)]&all;ball[r][i]=z;}
    }
    adj=0;int j=0;for(int a=0;a<3;a++)for(int b=a+1;b<3;b++,j++)if(g.a[ports[a]]>>ports[b]&1)adj|=1<<j;
    L=g.n-1;U done=0;for(int i=0;i<L;i++){int best=-1,x=-1;
        for(U b=all&~done;b;b&=b-1){int u=lo(b),s=100*pop(done&ball[1][u])+10*pop(done&ball[2][u])+pop(done&ball[3][u]);if(s>best){best=s;x=u;}}
        orderV[i]=x;done|=1u<<x;
    }
    bits.fill(0);++stamp;dfs(0);return true;
}
struct Cell{T t;int n=0;};
map<array<int,3>,Cell> groups;
int main(){
    gen();init();int count=0;
    for(int n=4;n<=16;n+=2)for(auto &h:lib[n])for(int v=0;v<n;v++){
        if(!profile(h.g,v))continue;count++;
        for(int k=0;k<6;k++){
            int a=permAdj[k][adj];if(a!=0&&a!=1&&a!=3&&a!=7)continue;
            T tab{};for(int w=0;w<92;w++)for(uint64_t z=bits[w];z;z&=z-1){
                int e=pe[k][64*w+__builtin_ctzll(z)];tab[e/64]|=1ULL<<(e%64);
            }
            int low0=0,low1=0;
            for(int b=0;b<4;b++)for(int d=0;d<2;d++){
                int x=idx[0][1][d],y=(b&2)?idx[1][0][d]:x,z=(b&1)?idx[1][0][d]:x;
                int e=324*x+18*y+z;if(tab[e/64]>>(e%64)&1)(d?low1:low0)|=1<<b;
            }
            for(array<int,3> key: {array<int,3>{a,-1,-1},{a,low1,-1},{a,low1,low0}}){
                auto &c=groups[key];if(!c.n++)c.t=tab;else for(int w=0;w<92;w++)c.t[w]&=tab[w];
            }
        }
    }assert(count==72892);
    for(auto &[key,c]:groups){
        printf("%d %d %d %d ",key[0],key[1],key[2],c.n);
        for(uint64_t q:c.t)printf("%016llx",(unsigned long long)q);puts("");
    }
}
'''
t=time.monotonic()
with TemporaryDirectory(dir=".") as name:
    w=Path(name).resolve()
    (w/"g.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","-march=native",str(w/"g.cpp"),"-o",str(w/"g")],check=True)
    lines=subprocess.check_output([str(w/"g")],text=True,timeout=260).splitlines()
groups={}
for line in lines:
    a,b,c,n,hexes=line.split()
    table=sum(int(hexes[i:i+16],16)<<(4*i) for i in range(0,len(hexes),16))
    groups[int(a),int(b),int(c)]=(int(n),table)
for depth in range(3):
    rows=[(k,n,s) for k,(n,s) in groups.items() if sum(x!=-1 for x in k[1:])==depth]
    print("depth",depth,"groups",len(rows),"intersection sizes",sorted(Counter(s.bit_count() for _,_,s in rows).items()))
    if depth==0:print("adjacency masks, multiplicities, sizes:",[(k[0],n,s.bit_count()) for k,n,s in rows])
    # Encode intersections compactly by joint compression; cap the transcript.
    alphabet=sorted({s for _,_,s in rows})
    payload=b"".join(s.to_bytes(729,"little") for s in alphabet)
    comp=base64.b85encode(zlib.compress(payload,9)).decode()
    print("compressed bytes in base85:",len(comp))
    if len(comp)<9000:
        print("key-to-table:",[(k,alphabet.index(s)) for k,_,s in rows])
        print("payload:",comp)
print("seconds",round(time.monotonic()-t,2))
```
