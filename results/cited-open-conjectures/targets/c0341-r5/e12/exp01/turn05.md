```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

# Independent certificate pass: break all remaining rim ties using the
# embedding, reconstruct all 31 triples, then check the original 38 edges.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
using namespace std;
using U=uint32_t; using B=uint64_t; using N=int64_t; using C=unsigned char;
int pc(U x){return __builtin_popcount(x);}
int pop(U&x){int i=__builtin_ctz(x);x&=x-1;return i;}
int popb(B&x){int i=__builtin_ctzll(x);x&=x-1;return i;}
void need(bool x){if(!x){fprintf(stderr,"certificate or invariant failure\n");abort();}}
struct Gap{int h,p,q;};
using Rule=vector<Gap>;
N D[9][61],G[9][61][9];
vector<Rule> rules[9][61];bool built[9][61];
N disk(int,int);
N gaps(int r,int p,int q){
    if(!p||!q)return !r&&!p&&!q;
    N&v=G[r][p][q];if(v>=0)return v;
    v=gaps(r,p-1,q-1);
    for(int h=1;h<=r;h++)for(int a=1;a<=p;a++)for(int b=1;b<=q;b++)
        if(N m=disk(h,a+b))v+=m*gaps(r-h,p-a,q-b);
    return v;
}
N disk(int r,int d){
    if(r<1||d<4||d>7*r+2||(r-d)%2||(d%2&&d<9))return 0;
    N&v=D[r][d];if(v<0)v=gaps(r-1,d-1,8);return v;
}
void make(vector<Rule>&rs,Rule&w,int r,int p,int q){
    if(!p||!q){if(!p&&!q&&!r)rs.push_back(w);return;}
    if(gaps(r,p-1,q-1)){
        w.push_back({0,1,1});make(rs,w,r,p-1,q-1);w.pop_back();
    }
    for(int h=1;h<=r;h++)for(int a=1;a<=p;a++)for(int b=1;b<=q;b++)
        if(disk(h,a+b)&&gaps(r-h,p-a,q-b)){
            w.push_back({h,a,b});make(rs,w,r-h,p-a,q-b);w.pop_back();
        }
}
auto& getrules(int r,int d){
    if(!built[r][d]){Rule w;make(rules[r][d],w,r-1,d-1,8);built[r][d]=true;}
    return rules[r][d];
}
struct Graph{
    U e[31]={};int n=4;
    void add(int u,int v){e[u]|=U(1)<<v;e[v]|=U(1)<<u;}
    U step(U t)const{U s=0;while(t)s|=e[pop(t)];return s;}
    bool bad(int x,int y,int q)const{
        if(q==1&&(e[x]>>y&1))return true;
        int t=7-q;if(t<0)return false;
        U a=U(1)<<x,b=U(1)<<y;
        for(int i=0;i<t/2;i++)a=step(a);
        for(int i=0;i<(t+1)/2;i++)b=step(b);
        return (a&b)!=0;
    }
};
struct Hole{int r,d;C v[32];};
struct Jobs{Hole h[8];int n;};
C faces[8][9];int nf=0,target,root;
C rot[2][31][31];
void face(const C*v,int n){
    for(int i=0;i<n;i++){
        int a=v[(i+n-1)%n],u=v[i],b=v[(i+1)%n];
        rot[0][u][a]=b;rot[1][u][b]=a;
    }
}
int code(const Graph&g,int k,C*out){
    C id[31],vert[31],anchor[31];memset(id,255,sizeof id);
    int s=k/4,p=k%4,m=1,t=0;
    id[p]=0;vert[0]=p;anchor[0]=(p+(s?3:1))%4;
    for(int i=0;i<m;i++){
        int u=vert[i],v=anchor[i],d=pc(g.e[u]);out[t++]=d;
        for(int j=0;j<d;j++){
            if(id[v]==255){id[v]=m;vert[m]=v;anchor[m++]=u;}
            out[t++]=id[v];v=rot[s][u][v];
        }
        need(v==anchor[i]);
    }
    need(m==g.n);return t;
}
bool canonical(const Graph&g){
    int d[4],h[4]={};for(int i=0;i<4;i++)d[i]=pc(g.e[i]);
    U ties=254;
    for(int pass=0;pass<2;pass++){
        int *w=pass?h:d;
        for(U x=ties;x;){
            int k=pop(x),p=k%4,f=k<4?1:-1;
            for(int j=0;j<4;j++){
                int a=w[(p+f*j+8)%4]-w[j];
                if(a<0)return false;if(a>0){ties^=1u<<k;break;}
            }
        }
        if(!ties)return true;
        if(!pass)for(int i=0;i<4;i++)for(U x=g.e[i]&~U(15);x;){
            int v=pop(x),q=pc(g.e[v]);h[i]+=q*q;
        }
    }
    C outer[]={0,3,2,1};face(outer,4);
    for(int i=0;i<nf;i++)face(faces[i],9);
    C orig[110],other[110];int n=code(g,0,orig);
    while(ties){
        int k=pop(ties);need(code(g,k,other)==n);
        if(memcmp(other,orig,n)<0)return false;
    }
    return true;
}
constexpr B ALL=(B(1)<<35)-1;
constexpr int lr[]={8,1,12,3,14,7,15};
int tr[35],idx[128],ov[35][35],comp[16][16];
B allow[16][35],reach[32][35];C nxt[32][35][35];bool star[16][16][16];
const int rim[3][4]={{7,56,7,56},{7,56,67,56},{7,56,7,88}};
void tables(){
    int n=0;for(int x=0;x<128;x++)if(pc(x)==3){tr[n]=x;idx[x]=n++;}
    for(int i=0;i<35;i++)for(int j=0;j<35;j++){
        int o=pc(tr[i]&tr[j]);ov[i][j]=1<<o;
        for(int r=0;r<16;r++)if(r>>o&1)allow[r][i]|=B(1)<<j;
    }
    for(int i=0;i<35;i++)reach[0][i]=B(1)<<i;
    for(int l=1;l<32;l++)for(int i=0;i<35;i++)for(int j=0;j<35;j++){
        B x=allow[1][i]&reach[l-1][j];
        need(bool(x)==bool(lr[min(l,6)]&ov[i][j]));
        if(x){reach[l][i]|=B(1)<<j;nxt[l][i][j]=__builtin_ctzll(x);}
    }
    for(int r=0;r<16;r++)for(int s=0;s<16;s++)for(int j=0;j<35;j++)
        if(allow[r][0]&allow[s][j])comp[r][s]|=ov[0][j];
    for(int r=1;r<15;r++)for(int s=1;s<15;s++)for(int t=1;t<15;t++){
        bool ok=true;
        for(int j=0;j<35&&ok;j++)for(int k=0;k<35&&ok;k++)
            if((comp[r][s]&ov[0][j])&&(comp[r][t]&ov[0][k])&&
               (comp[s][t]&ov[j][k])&&!(allow[r][0]&allow[s][j]&allow[t][k]))ok=false;
        star[r][s][t]=ok;
    }
}
struct Del{int u,d,v[3],r[3];};
struct Path{int u,v,l,m;};
struct Kernel{
    U adj[18]={},live;C R[18][18],orig[18],mid[31];int n=0,np=0,nm=0,nd=0;
    Path paths[26];Del del[18];
    void put(int u,int v,int r){
        need(u!=v);if(adj[u]>>v&1)r&=R[u][v];need(r!=0);
        if(r==15)return;
        adj[u]|=U(1)<<v;adj[v]|=U(1)<<u;R[u][v]=R[v][u]=r;
    }
    void setup(const Graph&g){
        U ends=15;int id[31];
        for(int v=4;v<g.n;v++)if(pc(g.e[v])!=2)ends|=U(1)<<v;
        for(U z=ends;z;){int u=pop(z);id[u]=n;orig[n++]=u;}
        need(n<=18);live=(U(1)<<n)-1;
        for(U z=ends;z;){
            int u=pop(z);
            for(U x=g.e[u];x;){
                int v=pop(x),p=u,l=1;C tmp[31];
                while(!(ends>>v&1)){
                    tmp[l-1]=v;int w=__builtin_ctz(g.e[v]^(U(1)<<p));p=v;v=w;++l;
                }
                need(u!=v);if(u>v)continue;
                paths[np++]={id[u],id[v],l,nm};memcpy(mid+nm,tmp,l-1);nm+=l-1;
                put(id[u],id[v],lr[min(6,l)]);
            }
        }
        need(nm+n==g.n&&np==n+target-1);
    }
    void reduce(){
        for(;;){
            int u=-1,best=4;
            for(U x=live&~U(15);x;){
                int v=pop(x),d=pc(adj[v]);if(d>=best)continue;
                if(d==3){U y=adj[v];int a=pop(y),b=pop(y),c=pop(y);
                    if(!star[R[v][a]][R[v][b]][R[v][c]])continue;}
                best=d;u=v;if(d<=1)break;
            }
            if(u<0)return;
            Del&a=del[nd++];a.u=u;a.d=0;
            for(U x=adj[u];x;){
                int v=pop(x);adj[v]^=U(1)<<u;
                a.v[a.d]=v;a.r[a.d++]=R[u][v];
                for(U y=x;y;){int w=pop(y);put(v,w,comp[R[u][v]][R[u][w]]);}
            }
            live^=U(1)<<u;
        }
    }
    bool solve(U un,const array<B,18>&d,int*c)const{
        if(!un)return true;
        int u=-1,best=36,tie=-1;
        for(U x=un;x;){
            int v=pop(x),s=__builtin_popcountll(d[v]),h=pc(adj[v]&un);
            if(s<best||(s==best&&h>tie)){u=v;best=s;tie=h;}
        }
        un^=U(1)<<u;
        for(B x=d[u];x;){
            int i=popb(x);auto a=d;bool ok=true;
            for(U y=adj[u]&un;y;){
                int v=pop(y);a[v]&=allow[R[u][v]][i];if(!a[v]){ok=false;break;}
            }
            if(ok&&solve(un,a,c)){c[u]=i;return true;}
        }
        return false;
    }
    void witness(int law,U*out)const{
        int c[18];array<B,18>d;d.fill(ALL);
        for(int u=0;u<4;u++)c[u]=idx[rim[law][u]];
        for(int u=0;u<4;u++)for(U x=adj[u];x;){
            int v=pop(x);
            if(v<4)need(R[u][v]&ov[c[u]][c[v]]);
            else d[v]&=allow[R[u][v]][c[u]];
        }
        need(solve(live&~U(15),d,c));
        for(int j=nd;j-->0;){
            const auto&a=del[j];B x=ALL;
            for(int i=0;i<a.d;i++)x&=allow[a.r[i]][c[a.v[i]]];
            need(x!=0);c[a.u]=__builtin_ctzll(x);
        }
        int sh=7*law;
        for(int i=0;i<n;i++)out[orig[i]]|=U(tr[c[i]])<<sh;
        for(int i=0;i<np;i++){
            const auto&p=paths[i];int x=c[p.u],y=c[p.v];
            need(reach[p.l][x]>>y&1);
            for(int a=0;a<p.l-1;a++){
                x=nxt[p.l-a][x][y];out[mid[p.m+a]]|=U(tr[x])<<sh;
            }
        }
    }
};
N accepted,tested,hist[15];bool example=false;
void finish(const Graph&g){
    ++accepted;need(nf==target&&g.n==(7*target+6)/2);
    if(!canonical(g))return;
    ++tested;Kernel k;k.setup(g);k.reduce();int h=pc(k.live)-4;++hist[h];
    U cert[31]={};for(int l=0;l<3;l++)k.witness(l,cert);
    int m=0;
    for(int u=0;u<g.n;u++){
        for(int l=0;l<3;l++){
            int t=(cert[u]>>(7*l))&127;need(pc(t)==3);
            if(u<4)need(t==rim[l][u]);
        }
        for(U x=g.e[u]&~((U(2)<<u)-1);x;){
            int v=pop(x);need(!(cert[u]&cert[v]));++m;
        }
    }
    need(m==(9*target+4)/2);
    if(target==8&&h>=12&&!example){
        example=true;printf("sample kernel=%d facial 9-cycles:",h);
        for(int j=0;j<nf;j++){
            printf(" [");for(int a=0;a<9;a++)printf("%s%d",a?",":"",int(faces[j][a]));printf("]");
        }
        for(int l=0;l<3;l++){
            printf("\nlaw%d masks:",l);
            for(int u=0;u<g.n;u++)printf(" %u",(cert[u]>>(7*l))&127);
        }
        puts("");fflush(stdout);
    }
}
void search(const Graph&g,const Jobs&j,bool first=false){
    if(!j.n){finish(g);return;}
    const Hole&z=j.h[j.n-1];auto&rs=getrules(z.r,z.d);
    for(int k=first?root:0;k<(first?root+1:(int)rs.size());k++){
        int save=nf;C*f=faces[nf++];int fi=1;f[0]=z.v[0];
        Graph b=g;Jobs a=j;--a.n;int pos=1;bool ok=true;
        for(auto t:rs[k]){
            int x=z.v[pos%z.d],y=z.v[(pos+t.p)%z.d];f[fi++]=x;
            if(!t.h){++pos;continue;}
            if(b.bad(x,y,t.q)){ok=false;break;}
            int base=b.n,last=x;
            for(int i=1;i<t.q;i++){need(b.n<31);f[fi++]=b.n;b.add(last,b.n);last=b.n++;}
            b.add(last,y);
            C*vv;
            if(t.h==1){need(t.p+t.q==9);vv=faces[nf++];}
            else{Hole&v=a.h[a.n++];v.r=t.h;v.d=t.p+t.q;vv=v.v;}
            for(int i=0;i<=t.p;i++)vv[i]=z.v[(pos+i)%z.d];
            for(int i=1;i<t.q;i++)vv[t.p+i]=base+t.q-1-i;
            pos+=t.p;
        }
        if(ok){need(fi==9);search(b,a);}
        nf=save;
    }
}
int main(){
    memset(D,-1,sizeof D);memset(G,-1,sizeof G);tables();
    auto start=chrono::steady_clock::now();
    for(int r:{4,6,8}){
        target=r;tested=accepted=0;memset(hist,0,sizeof hist);
        Graph g;for(int i=0;i<4;i++)g.add(i,(i+1)%4);
        Jobs j{};j.n=1;j.h[0].r=r;j.h[0].d=4;
        for(int i=0;i<4;i++)j.h[0].v[i]=i;
        for(root=0;root<(int)getrules(r,4).size();root++){
            search(g,j,true);
            printf("r=%d root=%d cumulative rooted=%lld orbits=%lld seconds=%.2f\n",r,root,
                (long long)accepted,(long long)tested,chrono::duration<double>(chrono::steady_clock::now()-start).count());
            fflush(stdout);
        }
        printf("r=%d full witnesses checked=%lld orbit histogram:",r,(long long)(3*tested));
        for(int h=0;h<15;h++)if(hist[h])printf(" %d:%lld",h,(long long)hist[h]);
        puts("");fflush(stdout);
    }
}
'''
with TemporaryDirectory(prefix="rimcert_") as tmp:
    p=Path(tmp)
    (p/"run.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","-march=native",
                    str(p/"run.cpp"),"-o",str(p/"run")],check=True)
    subprocess.run([str(p/"run")],check=True,timeout=281)
```
