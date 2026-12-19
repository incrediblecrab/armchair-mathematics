```python
from pathlib import Path
import subprocess, shutil

w = Path("fourrim8_sngv62wk")
base = (w/"enum.cpp").read_text()
a = base.index("void finish(")
b = base.index("void search(", a)
solver = r'''
using B=uint64_t;
const B ALL=(B(1)<<35)-1;
int triples[35],idx[128], ov[35][35], compo[16][16];
B allow[16][35];
bool star[16][16][16];
void tables(){
    int n=0;
    for(int x=0;x<128;x++)if(__builtin_popcount(x)==3){idx[x]=n;triples[n++]=x;}
    for(int i=0;i<35;i++)for(int j=0;j<35;j++){
        int o=__builtin_popcount(triples[i]&triples[j]);ov[i][j]=1<<o;
        for(int r=0;r<16;r++)if(r>>o&1)allow[r][i]|=B(1)<<j;
    }
    for(int r=0;r<16;r++)for(int s=0;s<16;s++)for(int j=0;j<35;j++)
        if(allow[r][0]&allow[s][j])compo[r][s]|=ov[0][j];
    // Validate every entry, not only the normalized endpoint.
    for(int r=0;r<16;r++)for(int s=0;s<16;s++)
        for(int i=0;i<35;i++)for(int j=0;j<35;j++)
            if(bool(allow[r][i]&allow[s][j])!=bool(compo[r][s]&ov[i][j]))abort();
    for(int r=1;r<15;r++)for(int s=1;s<15;s++)for(int t=1;t<15;t++){
        bool ok=true;
        for(int j=0;j<35&&ok;j++)for(int k=0;k<35&&ok;k++)
            if((compo[r][s]&ov[0][j])&&(compo[r][t]&ov[0][k])&&
               (compo[s][t]&ov[j][k])&&!(allow[r][0]&allow[s][j]&allow[t][k]))ok=false;
        star[r][s][t]=ok;
    }
}
int rel(int len){
    if(len>=6)return 15;
    int a[]={8,1,12,3,14,7};
    return a[len];
}
int pc(U x){return __builtin_popcount(x);}
int pop(U&x){int i=__builtin_ctz(x);x&=x-1;return i;}
int popb(B&x){int i=__builtin_ctzll(x);x&=x-1;return i;}
struct Kernel{
    U nbr[18]={},live=0;
    unsigned char val[18][18]={};
    bool good=true;
    void put(int u,int v,int r){
        if(u==v){good &= (r&8)!=0;return;}
        if(nbr[u]>>v&1)r &= val[u][v];
        if(r==15)return;
        if(!r){good=false;return;}
        val[u][v]=val[v][u]=r;
        nbr[u]|=U(1)<<v;nbr[v]|=U(1)<<u;
    }
    void setup(const Graph &g){
        int id[31],n=0;
        U end=15;
        for(int u=4;u<g.n;u++)if(pc(g.e[u])!=2)end|=U(1)<<u;
        U e=end;while(e)id[pop(e)]=n++;
        if(n>18)abort();
        live=(U(1)<<n)-1;
        for(U es=end;es;){
            int u=pop(es);
            for(U adj=g.e[u];adj;){
                int v=pop(adj),prev=u,l=1;
                while(!(end>>v&1)){
                    int next=__builtin_ctz(g.e[v]^(U(1)<<prev));prev=v;v=next;l++;
                }
                if(u<v)put(id[u],id[v],rel(l));
                if(v==u)abort(); // a loop thread contradicts 2-connectivity
            }
        }
    }
    void reduce(){
        while(good){
            int best=-1,deg=4;U pool=live&~U(15);
            while(pool){
                int u=pop(pool),d=pc(nbr[u]);
                if(d>=deg)continue;
                if(d==3){
                    U x=nbr[u];int a=pop(x),b=pop(x),c=pop(x);
                    if(!star[val[u][a]][val[u][b]][val[u][c]])continue;
                }
                best=u;deg=d;if(d<2)break;
            }
            if(best<0)return;
            int u=best;U x=nbr[u];
            while(x){
                int v=pop(x);nbr[v]^=U(1)<<u;
                for(U y=x;y;){int t=pop(y);put(v,t,compo[val[u][v]][val[u][t]]);}
            }
            live^=U(1)<<u;
        }
    }
    bool solve(U un,const array<B,18>&d)const{
        if(!un)return true;
        int u=-1,best=36,db=-1;
        for(U t=un;t;){
            int v=pop(t),sz=__builtin_popcountll(d[v]),degree=pc(nbr[v]&un);
            if(sz<best||(sz==best&&degree>db)){best=sz;db=degree;u=v;}
        }
        un^=U(1)<<u;
        for(B opts=d[u];opts;){
            int c=popb(opts);
            array<B,18> a=d;
            bool ok=true;
            for(U x=nbr[u]&un;x;){
                int v=pop(x);a[v]&=allow[val[u][v]][c];if(!a[v]){ok=false;break;}
            }
            if(ok&&solve(un,a))return true;
        }
        return false;
    }
    bool check(int law)const{
        int rim[]={7,56,law==1?67:7,law==2?88:56};
        array<B,18>d;d.fill(ALL);
        for(int u=0;u<4;u++){
            int c=idx[rim[u]];
            for(U x=nbr[u];x;){
                int v=pop(x);
                if(v<4){if(!(val[u][v]&ov[c][idx[rim[v]]]))return false;}
                else {d[v]&=allow[val[u][v]][c];if(!d[v])return false;}
            }
        }
        return solve(live&~U(15),d);
    }
};
// Keep the lexicographically least directed rim word. Ties are retained.
bool oriented(const Graph&g){
    int d[4],h[4];for(int i=0;i<4;i++){d[i]=pc(g.e[i]);h[i]=0;}
    bool tie=false;
    for(int f:{1,-1})for(int p=0;p<4;p++)if(f!=1||p!=0){
        int j=0;
        for(;j<4;j++){int t=d[(p+f*j+8)%4]-d[j];if(t<0)return false;if(t>0)break;}
        if(j==4)tie=true;
    }
    if(!tie)return true;
    for(int i=0;i<4;i++)for(U x=g.e[i]&~U(15);x;){
        int v=pop(x),q=pc(g.e[v]); h[i]+=q*q;
    }
    for(int f:{1,-1})for(int p=0;p<4;p++)if(f!=1||p!=0){
        int j=0;for(;j<4;j++)if(d[(p+f*j+8)%4]!=d[j])break;
        if(j<4)continue;
        for(j=0;j<4;j++){int t=h[(p+f*j+8)%4]-h[j];if(t<0)return false;if(t>0)break;}
    }
    return true;
}
N seen=0,tested=0,hist[19]={},fail[3]={};int stride=1,offset=0;
void finish(const Graph&g){
    if(g.n!=(7*target+6)/2)abort();++accepted;
    if(!oriented(g))return;
    if(seen++%stride!=offset)return;
    tested++;
    Kernel k;k.setup(g);k.reduce();hist[pc(k.live)-4]++;
    for(int l=0;l<3;l++)if(!k.good||!k.check(l)){
        if(fail[l]++==0){
            cout<<"failed (7:3) law "<<l<<" edges";
            for(int u=0;u<g.n;u++)for(U x=g.e[u];x;){int v=pop(x);if(u<v)cout<<" "<<u<<":"<<v;}
            cout<<endl;
        }
    }
}
'''
base = base[:a]+solver+base[b:]
base = base.replace('target=atoi(argv[1]);', 'tables();target=atoi(argv[1]);')
base = base.replace('if(argc>4){','if(argc>4){stride=atoi(argv[4]);offset=argc>5?atoi(argv[5]):0;}\n    if(false){')
base = base.replace('search(g,j,true);','''search(g,j,true);
    cout<<"oriented="<<seen<<" tested="<<tested<<" failures="<<fail[0]<<","<<fail[1]<<","<<fail[2]<<" interior kernel histogram:";
    for(int h=0;h<19;h++)if(hist[h])cout<<" "<<h<<":"<<hist[h];
    cout<<endl;''')
(w/"check.cpp").write_text(base)
cc=shutil.which("g++") or shutil.which("clang++")
subprocess.run([cc,"-std=c++17","-O3","-DNDEBUG",str(w/"check.cpp"),"-o",str(w/"check")],check=True)
for args in (["4","0","3"],["6","0","3"],["8","0","3","160"]):
    subprocess.run([str(w/"check"),*args],check=True,timeout=140)
``` 

