```python
from pathlib import Path
import sys, pickle, subprocess, time
w=Path("/tmp/fiveport17_6f8yazdt")
sys.path.insert(0,str(w))
import exp17 as e
cfg=pickle.loads((w/"configs.pkl").read_bytes())
ps=e.orbitreps(())
assert len(ps)==30 and all(p in ps for s,pp in cfg for p in pp)
with (w/"geom").open("w") as f:
    for s,pp in cfg:
        mark,free,cyc,edges=e.geometry(s)
        print(sum(1<<ps.index(p) for p in pp),*mark,*free,*[x for i in range(9,26) for x in cyc[i]],file=f)
(w/"perms").write_text("\n".join(" ".join(map(str,p)) for p in ps))
(w/"fast.cpp").write_text(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using U=uint32_t;
using Cl=array<int,26>;
using Dom=array<uint8_t,26>;
int pc(U x){return __builtin_popcount(x);}
int lb(U x){return __builtin_ctz(x);}
const int ends[5][2]={{0,2},{0,3},{1,2},{1,3},{2,3}};
int perms[30][5], dig[4][4], a4[4]={1,2,4,8};
uint8_t baseAccept[248832];
U states[248832];
uint16_t gac[65536];
int pop[16], uni[16];
bool exactly2(int a,int b,int c){return (a==b)+(a==c)+(b==c)==1;}
void tables(){
    ifstream pf("perms");
    for(auto &p:perms)for(int &x:p)pf>>x;
    assert(pf);
    int id=0;
    for(int a=0;a<4;a++)for(int b=0;b<4;b++)if(a!=b)dig[a][b]=id++;
    int c[9];
    for(int code=0;code<(1<<18);code++){
        for(int i=0;i<9;i++)c[i]=(code>>(2*i))&3;
        if(c[0]==c[1]||!exactly2(c[1],c[4],c[5])||!exactly2(c[0],c[6],c[7])||
            !exactly2(c[4],c[6],c[8])||!exactly2(c[5],c[7],c[8]))continue;
        int ds[5][4]; bool ok=true;
        for(int i=0;i<5;i++){
            int s=c[i+4],l=c[ends[i][0]],r=c[ends[i][1]],n=0;
            if(l==s||r==s){ok=false;break;}
            for(int a=0;a<4;a++)if(a!=s&&exactly2(l,r,a))
                for(int b=0;b<4;b++)if(b!=a&&b!=s)ds[i][n++]=dig[a][b];
            assert(n==4);
        }
        if(ok)for(int j=0;j<1024;j++){
            int v=0;
            for(int i=0;i<5;i++)v=12*v+ds[i][(j>>(2*i))&3];
            baseAccept[v]=1;
        }
    }
    for(int i=0;i<248832;i++){
        int d[5],x=i;
        for(int j=4;j>=0;j--){d[j]=x%12;x/=12;}
        for(int p=0;p<30;p++){
            int z[5];for(int j=0;j<5;j++)z[perms[p][j]]=d[j];
            int k=0;for(int u:z)k=k*12+u;
            if(baseAccept[k])states[i]|=1u<<p;
        }
    }
    for(int i=0;i<16;i++){pop[i]=pc(i);uni[i]=i?lb(i):-1;}
    for(int i=0;i<65536;i++){
        int t[4]; bool done=false;
        for(int j=0;j<4;j++){
            int d=(i>>(j*4))&15;
            if(!d){done=true;break;}
            if(d&(d-1)){
                int b=(d&-d)<<(4*j),r=(d&(d-1))<<(4*j);
                gac[i]=gac[i-b]|gac[i-r];done=true;break;
            }
            t[j]=lb(d);
        }
        if(!done&&t[0]!=t[1]&&t[0]!=t[2]&&t[0]!=t[3]&&exactly2(t[1],t[2],t[3]))gac[i]=i;
    }
}
struct Geo{U mask;int mark[5],fr[12],cn[26][2];};
int N[26][3],deg[26];U incident[26];
void edge(int u,int v){assert(deg[u]<3&&deg[v]<3);N[u][deg[u]++]=v;N[v][deg[v]++]=u;}
bool check(const Cl &c){
    for(int v=0;v<26;v++){
        for(int u:N[v])if(c[u]==c[v])return false;
        if(!exactly2(c[N[v][0]],c[N[v][1]],c[N[v][2]]))return false;
    }
    return true;
}
bool four(Dom d,U pending,Cl &c){
    while(pending){
        int v=lb(pending);pending&=pending-1;
        const int* n=N[v]; int s=d[v]+(d[n[0]]<<4)+(d[n[1]]<<8)+(d[n[2]]<<12);
        int t=gac[s];if(!t)return false;
        if(t!=s){
            for(int j=0;j<4;j++,t>>=4){
                int u=j?n[j-1]:v;
                if(d[u]!=(t&15)){d[u]=t&15;pending|=incident[u];}
            }
            pending&=~(1u<<v);
        }
    }
    int x=-1,k=5;
    for(int i=0;i<26;i++)if(pop[d[i]]>1&&pop[d[i]]<k){k=pop[d[i]];x=i;if(k==2)break;}
    if(x<0){for(int i=0;i<26;i++)c[i]=uni[d[i]];return true;}
    for(int b=d[x];b;b&=b-1){d[x]=b&-b;if(four(d,incident[x],c))return true;}
    return false;
}
using LL=long long;
LL nodes[27];
bool fresh(Cl &c,int k,int dp,int K){
    nodes[dp]++;
    if(dp==26)return true;
    int x=-1,score=-1,sz=99;U opt=0;
    for(int v=0;v<26;v++)if(c[v]<0){
        U o=(1u<<min(K,k+1))-1;int sc=0;
        for(int u:N[v]){
            if(c[u]>=0){o&=~(1u<<c[u]);sc+=2;}
            int a=-1,b=-1;
            for(int w:N[u])if(w!=v){if(a==-1)a=c[w];else b=c[w];}
            if(a>=0&&b>=0){
                if(a==b)o&=~(1u<<a);else o&=(1u<<a)|(1u<<b);
                sc+=4;
            }else if(a>=0||b>=0)sc++;
        }
        if(!o)return false;
        if(pc(o)<sz||(pc(o)==sz&&sc>score)){x=v;opt=o;sz=pc(o);score=sc;}
    }
    for(;opt;opt&=opt-1){int col=lb(opt);c[x]=col;if(fresh(c,max(k,col+1),dp+1,K))return true;}
    c[x]=-1;return false;
}
const int NM=10395;
uint8_t matchv[NM][12],pairs0[12];
U todo[NM],legal[12],okmate[12],orderMask;
int step[13]={1,0,1,0,3,0,15,0,105,0,945,0,10395};
struct UF{
    int p[26];UF(){for(int i=0;i<26;i++)p[i]=i;}
    int root(int i){while(i!=p[i])i=p[i];return i;}
    void link(int a,int b){p[root(a)]=root(b);}
};
Geo g;int group[12];LL nmatch,calls,fails,uncnodes;
void initm(U left,int id,int d,UF f){
    if(!left){
        for(int i=0;i<12;i++)if(f.root(group[i])!=f.root(0))return;
        todo[id]=orderMask;nmatch++;
        memcpy(matchv[id],pairs0,12);return;
    }
    int u=lb(left);U r=left&(left-1);int mult=step[pc(r)-1];
    for(U bs=r&legal[u];bs;bs&=bs-1){
        int v=lb(bs);U b=1u<<v; auto h=f;h.link(group[u],group[v]);
        pairs0[d]=u;pairs0[d+1]=v;initm(r^b,id+mult*pc(r&(b-1)),d+2,h);
    }
}
void cut(U left,int id,U mask){
    if(!left){todo[id]&=~mask;return;}
    int u=lb(left);U r=left&(left-1);int mult=step[pc(r)-1];
    for(U bs=r&okmate[u];bs;bs&=bs-1){
        int v=lb(bs);U b=1u<<v;
        cut(r^b,id+mult*pc(r&(b-1)),mask);
    }
}
void graph(int id,int p){
    memset(deg,0,sizeof deg);
    edge(0,1);
    for(int j=0;j<5;j++){edge(ends[j][0],4+j);edge(ends[j][1],4+j);edge(g.mark[j],4+perms[p][j]);}
    for(int v=9;v<26;v++)edge(v,g.cn[v][1]);
    for(int j=0;j<12;j+=2)edge(g.fr[matchv[id][j]],g.fr[matchv[id][j+1]]);
    for(int v=0;v<26;v++){assert(deg[v]==3);incident[v]=1u<<v;for(int u:N[v])incident[v]|=1u<<u;}
}
void work(int si){
    memset(todo,0,sizeof todo);memset(legal,0,sizeof legal);
    orderMask=g.mask;
    UF f;
    for(int v=9;v<26;v++)f.link(v,g.cn[v][1]);
    for(int v:g.mark)f.link(0,v);
    for(int i=0;i<12;i++){
        int u=g.fr[i];group[i]=f.root(u);
        for(int j=0;j<12;j++){
            int v=g.fr[j];if(v!=u&&v!=g.cn[u][0]&&v!=g.cn[u][1])legal[i]|=1u<<j;
        }
    }
    nmatch=calls=fails=uncnodes=0;
    initm(4095,0,0,f);
    for(int id=0;id<NM;id++)while(todo[id]){
        int p=lb(todo[id]);graph(id,p);Cl c;Dom d;d.fill(15);d[0]=1;d[1]=2;
        calls++;
        if(four(d,(1u<<26)-1,c)){
            assert(check(c));
            int sig=0,allow[26];
            for(int v=9;v<26;v++){
                int a=c[g.cn[v][0]],b=c[g.cn[v][1]],s=c[v];
                allow[v]=a==b?15^(1<<s)^(1<<a):(1<<a)|(1<<b);
                assert(pc(allow[v])==2);
            }
            for(int v:g.mark)sig=12*sig+dig[c[v]][lb(15^allow[v]^(1<<c[v]))];
            U mask=states[sig]&orderMask;
            assert(mask&(1u<<p));
            for(int i=0;i<12;i++){
                int u=g.fr[i];U b=0;
                for(U q=legal[i];q;q&=q-1){
                    int j=lb(q),v=g.fr[j];if((allow[u]&(1<<c[v]))&&(allow[v]&(1<<c[u])))b|=1u<<j;
                }
                okmate[i]=b;
            }
            cut(4095,0,mask);
            assert(!(todo[id]&(1u<<p)));
        }else{
            fails++;c.fill(-1);memset(nodes,0,sizeof nodes);
            if(fresh(c,0,0,26)){
                assert(check(c));Cl no;no.fill(-1);memset(nodes,0,sizeof nodes);assert(!fresh(no,0,0,4));
                cout<<"CANDIDATE "<<si<<" "<<p<<" "<<id<<"\nedges ";
                for(int v=0;v<26;v++)for(int u:N[v])if(v<u)cout<<v<<","<<u<<" ";
                cout<<"\ncolour ";for(int u:c)cout<<u<<" ";cout<<"\n4 counts ";for(auto n:nodes)cout<<n<<" ";cout<<endl;exit(42);
            }
            for(LL n:nodes)uncnodes+=n;
            todo[id]&=~(1u<<p);
        }
    }
}
int main(int argc,char**argv){
    tables();
    ifstream fi("geom");vector<Geo> G;Geo x{};
    while(fi>>x.mask){
        for(int &v:x.mark)fi>>v;for(int &v:x.fr)fi>>v;
        for(int i=9;i<26;i++)for(int &u:x.cn[i])fi>>u;
        assert(fi);G.push_back(x);
    }
    assert(G.size()==1990);
    int start=atoi(argv[1]),end=atoi(argv[2]);double secs=atof(argv[3]);
    auto now=[](){return chrono::steady_clock::now();};auto t=now();
    for(int i=start;i<end;i++){
        auto t0=now();g=G[i];work(i);
        double dt=chrono::duration<double>(now()-t0).count();
        ofstream fo("results",ios::app);
        fo<<i<<" "<<pc(g.mask)<<" "<<nmatch<<" "<<calls<<" "<<fails<<" "<<uncnodes<<" "<<dt<<endl;
        if(chrono::duration<double>(now()-t).count()>secs)break;
    }
}
''')
r=subprocess.run(["g++","-O3","-std=c++17","fast.cpp","-o","fast"],cwd=w,capture_output=True,text=True)
print("compiler",r.returncode,r.stderr,flush=True)
r.check_returncode()
r=subprocess.run(["./fast","0","1990","105"],cwd=w,capture_output=True,text=True,timeout=185)
print("run",r.returncode,r.stdout,r.stderr)
if (w/"results").exists():
    rows=[line.split() for line in (w/"results").read_text().splitlines()]
    print("last shape",rows[-1],"shapes",len(rows),"orders",sum(int(z[1]) for z in rows),
          "matching/order pairs",sum(int(z[1])*int(z[2]) for z in rows),
          "exact solver calls",sum(int(z[3]) for z in rows),"four failures",sum(int(z[4]) for z in rows))
```
