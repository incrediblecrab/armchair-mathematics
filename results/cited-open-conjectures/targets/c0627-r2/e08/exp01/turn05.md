```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, base64, zlib, time

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <vector>
using namespace std;
using A=array<int,5>;using U=uint64_t;
int pw[]={1,3,9,27,81,243},fc[]={1,1,2,6,24,120,720,5040,40320,362880,3628800};
int D[243][5],ad[243][243],ng[243],de[5][243],pe[24][81],C[86][6],cr[1<<20];
vector<int>un;vector<unsigned>T;
struct Parent{A f;int syn[9],aut=0;unsigned char n[243]{},sz[243]{};};
vector<Parent>P(1);
struct K{A f;int aut;};vector<K>Ks;
int rk(const A&s){int r=0;for(int j=0;j<5;j++)r+=C[(s[j]>>4)+j][j+1];return r;}
int pack(const A&s){int r=0;for(int j=0;j<5;j++)r|=(s[j]&15)<<(4*j);return r;}
int root(int*u,int x){while(u[x]!=x)x=u[x]=u[u[x]];return x;}
void merge(int*u,const A&b){int t[243]={};for(int j=0;j<5;j++)for(int x=0;x<pw[j];x++){
 t[x+pw[j]]=ad[t[x]][b[j]];t[x+2*pw[j]]=ad[t[x+pw[j]]][b[j]];}
 for(int x=0;x<243;x++){int a=root(u,x),c=root(u,t[x]);u[max(a,c)]=min(a,c);}}
void parent(const A&f,int key){
 int id=P.size(),cols[9],uf[243];iota(uf,uf+243,0);Parent p{};p.f=f;
 for(int j=0;j<4;j++){cols[j]=pw[j];int x=0;for(int i=0;i<5;i++)x+=D[f[i]][j]*pw[i];p.syn[j]=ng[x];}
 for(int j=0;j<5;j++){cols[4+j]=f[j];p.syn[4+j]=pw[j];}
 int ties=1;for(int j=0;j<5;){int l=j+1;while(l<5&&f[l]==f[j])l++;ties*=fc[l-j];
 for(int i=j+1;i<l;i++){A a={1,3,9,27,81};swap(a[j],a[i]);merge(uf,a);}j=l;}
 for(int mask=0;mask<512;mask++)if(__builtin_popcount((unsigned)mask)==4){
  int b[4],co[5],nb=0,nc=0;for(int j=0;j<9;j++)if(mask>>j&1)b[nb++]=cols[j];else co[nc++]=j;
  int coords[81],im[81]={};fill(coords,coords+81,-1);coords[0]=0;bool ok=true;
  for(int j=0;j<4;j++){if(coords[b[j]]>=0){ok=false;break;}for(int x=0;x<pw[j];x++){
   int y=im[x+pw[j]]=ad[im[x]][b[j]],z=im[x+2*pw[j]]=ad[y][b[j]];coords[y]=x+pw[j];coords[z]=x+2*pw[j];}}
  if(!ok)continue;for(int pi=0;pi<24;pi++){
   A s;for(int j=0;j<5;j++)s[j]=16*pe[pi][coords[cols[co[j]]]]+co[j];sort(s.begin(),s.end());
   int k=rk(s);if(!T[k])T[k]=(unsigned(id)<<14)|cr[pack(s)];else assert(int(T[k]>>14)==id);
   if(k==key){p.aut+=ties;A a;bool same=true;for(int j=0;j<5;j++){a[j]=p.syn[s[j]&15];same&=a[j]==pw[j];}if(!same)merge(uf,a);}
  }}
 for(int x=0;x<243;x++){p.n[x]=root(uf,x);p.sz[p.n[x]]++;}P.push_back(p);
}
void classify(){
 C[0][0]=1;for(int i=1;i<=85;i++){C[i][0]=1;for(int j=1;j<=5;j++)C[i][j]=C[i-1][j]+C[i-1][j-1];}
 for(int x=0;x<243;x++)for(int j=0;j<5;j++)D[x][j]=x/pw[j]%3;
 for(int x=0;x<243;x++){for(int j=0;j<5;j++){ng[x]+=(3-D[x][j])%3*pw[j];de[j][x]=x%pw[j]+x/pw[j+1]*pw[j];}
 for(int y=0;y<243;y++)for(int j=0;j<5;j++)ad[x][y]+=(D[x][j]+D[y][j])%3*pw[j];}
 array<int,4>a={0,1,2,3};int pi=0;do{for(int x=0;x<81;x++)for(int j=0;j<4;j++)pe[pi][x]+=D[x][a[j]]*pw[j];pi++;}while(next_permutation(a.begin(),a.end()));
 for(int i=0;i<(1<<20);i++){int used=0;bool ok=true;for(int j=0;j<5;j++){
 int v=i>>(4*j)&15;if(v>=9||(used>>v&1)){ok=false;break;}used|=1<<v;}if(ok){cr[i]=un.size();un.push_back(i);}}
 T.resize(C[85][5]);int key=0;for(int e=0;e<81;e++)for(int d=0;d<=e;d++)for(int c=0;c<=d;c++)for(int b=0;b<=c;b++)for(int a=0;a<=b;a++,key++)if(!T[key])parent({a,b,c,d,e},key);
 assert(P.size()==37160);vector<unsigned char>seen(P.size()*243);U mass=0;
 for(int id=1;id<int(P.size());id++)for(int v=0;v<243;v++){auto&p=P[id];int first=id*243+v;if(p.n[v]!=v||seen[first])continue;
 int col[10];for(int j=0;j<5;j++){col[j]=pw[j];col[5+j]=p.f[j]+81*D[v][j];}int same=0;
 for(int h=0;h<10;h++){int z=col[h];if(!z)continue;int t=0;while(!D[z][t])t++;int du=de[t][z];A s;int vals[5];
 for(int j=0;j<5;j++){int x=h==5+j?pw[t]:col[5+j],u=vals[j]=D[x][t]*D[z][t]%3;
 int f=ad[de[t][x]][u==0?0:u==1?ng[du]:du];s[j]=16*f+j;}sort(s.begin(),s.end());unsigned k=T[rk(s)];assert(k);
 int id2=k>>14,co=un[k&16383],w=0;for(int j=0;j<5;j++){int u=vals[s[j]&15],y=P[id2].syn[co>>(4*j)&15];w=ad[w][u==0?0:u==1?y:ng[y]];}
 int addr=id2*243+P[id2].n[w];seen[addr]=1;same+=(addr==first);}
 assert(same&&p.aut%p.sz[v]==0);K k{};k.aut=same*(p.aut/p.sz[v]);assert(fc[10]%k.aut==0);
 for(int j=0;j<5;j++)k.f[j]=col[5+j];Ks.push_back(k);mass+=fc[10]/k.aut;}
 assert(Ks.size()==679054&&mass==1506472167928ULL);vector<unsigned>().swap(T);vector<Parent>().swap(P);
}
struct Bits{U a[4]{};};
bool hit(const Bits&x,const Bits&y){return (x.a[0]&y.a[0])||(x.a[1]&y.a[1])||(x.a[2]&y.a[2])||(x.a[3]&y.a[3]);}
struct Node{int parent=-1,j=0,cost=0,loss=0,m0=9,code=0;};
vector<Node>ns(1);int dots[243][243],wt3[243];Bits allow3[243][3];
struct Miss{int id,node,m;};vector<Miss>ms;
void screen(){
 for(size_t i=0;i<ns.size();i++){auto p=ns[i];if(p.cost==4)continue;for(int j=p.j;j<10;j++){int v=p.code>>(2*j)&3;
 if(v!=2)ns.push_back({int(i),j,p.cost+1,v+1,max(9,8+3*p.cost),p.code+(1<<(2*j))});}}
 assert(ns.size()==891);for(int x=0;x<243;x++)for(int j=0;j<5;j++)wt3[x]+=D[x][j];
 for(int x=0;x<243;x++)for(int v=0;v<243;v++){int d=0;for(int j=0;j<5;j++)d+=D[x][j]*D[v][j];d%=3;dots[x][v]=d;
 for(int l=1;l<=2;l++)if(d<=2-l)allow3[x][l].a[v/64]|=U(1)<<(v%64);}
 int er[21];for(int s=0;s<=20;s++){int L=3*s;er[s]=min(L<=45?max(9,45-L):18,max({9,22-L,L-1}));}
 vector<Bits>cap(ns.size());for(auto&x:cap[0].a)x=~U(0);
 for(int id=0;id<int(Ks.size());id++){auto&k=Ks[id];Bits either[18]{};int col[10];for(int j=0;j<5;j++){col[j]=pw[j];col[j+5]=k.f[j];}
 for(int v=0;v<243;v++){int s=wt3[v];for(int j=0;j<5;j++)s+=dots[k.f[j]][v];if(er[s]<=17)either[er[s]].a[v/64]|=U(1)<<(v%64);}
 for(int m=10;m<=17;m++)for(int w=0;w<4;w++)either[m].a[w]|=either[m-1].a[w];
 for(int i=0;i<int(ns.size());i++){auto&p=ns[i];auto&b=cap[i];if(i){auto&u=allow3[col[p.j]][p.loss];for(int w=0;w<4;w++)b.a[w]=cap[p.parent].a[w]&u.a[w];}
 for(int m=p.m0;m<=17&&!hit(b,either[m]);m++)ms.push_back({id,i,m});}}
 assert(ms.size()==7898);
}
int guard,enc[243][243],negenc[243][243],len[243][243],neglen[243][243],W[243];
unsigned char good[18][191];vector<int>ds;int canonical[243];
void init(){
 for(int j=0;j<5;j++)guard|=16<<(5*j);
 for(int r=0;r<243;r++)for(int u=0;u<243;u++)for(int j=0;j<5;j++){int x=D[r][j]+3*D[u][j],y=(9-x)%9;
 enc[r][u]|=x<<(5*j);negenc[r][u]|=y<<(5*j);len[r][u]+=x;neglen[r][u]+=y;}
 for(int a=1;a<243;a++){int j=0;while(!D[a][j])j++;canonical[a]=D[a][j]==1?a:ng[a];if(canonical[a]==a)ds.push_back(a);}
 for(int m=9;m<=17;m++)for(int L=0;L<=80;L++)good[m][L]=(45-m<=L&&L<=45)||(22-m<=L&&L<=m+1);
}
bool allshift(int a,const int*c,int m){
 int pos[2][243],neg[2][243],valid[243],n=0;
 for(int i=0;i<2;i++){int r=i?W[a]:a;for(int u=0;u<243;u++){
 pos[i][u]=((c[i]-enc[r][u])&guard)==guard?len[r][u]:95;neg[i][u]=((c[i]-negenc[r][u])&guard)==guard?neglen[r][u]:95;}}
 for(int u=0;u<243;u++)if(pos[0][u]<95||neg[0][u]<95)valid[n++]=u;
 for(int b=0;b<243;b++){bool yes=false;for(int t=0;t<n;t++){int u=valid[t],v=ad[W[u]][b];
 if(good[m][pos[0][u]+pos[1][v]]||good[m][neg[0][u]+neg[1][v]]){yes=true;break;}}if(!yes)return false;}
 return true;
}
U trials=0,tot[18]{},fail[18]{},byclass[18]{};
int last[18]{},active,mcur,idcur,caps[10];bool failedClass[18];FILE*exc;
bool universal(){
 int c[2]={guard,guard},suggest=0;for(int j=0;j<10;j++){c[j/5]+=caps[j]<<(5*(j%5));if(j<5)suggest+=pw[j]*(caps[j]%3);}
 bool tried[243]{};auto test=[&](int a){if(!a||tried[a])return false;tried[a]=true;trials++;if(!allshift(a,c,mcur))return false;last[mcur]=a;return true;};
 if(test(last[mcur])||test(canonical[suggest]))return true;
 for(int a:ds)if(test(a))return true;return false;
}
void expand(int j,int extra){
 if(j==10){if(extra)return;tot[mcur]++;if(!universal()){
 fail[mcur]++;failedClass[mcur]=true;
 for(int v:Ks[idcur].f)fputc(v,exc);fputc(mcur,exc);for(int i=0;i<10;i+=2)fputc(caps[i]+16*caps[i+1],exc);
 }return;}
 int l=active>>(2*j)&3;
 for(int d=0;d<=min({extra,2,7-3*l});d++){caps[j]=8-3*l-d;expand(j+1,extra-d);}
}
void lifts(){
 init();exc=fopen("exc.bin","wb");int old=-1,coarse=0;
 for(auto r:ms){
  if(old!=r.id){for(int m=9;m<=17;m++){byclass[m]+=failedClass[m];failedClass[m]=false;last[m]=0;}
   old=r.id;for(int u=0;u<243;u++){W[u]=0;for(int j=0;j<5;j++)W[u]+=pw[j]*dots[Ks[old].f[j]][u];}}
  auto&p=ns[r.node];int extra=r.m-5-3*p.cost;
  mcur=r.m;idcur=r.id;active=p.code;
  for(int j=0;j<10;j++){int l=p.code>>(2*j)&3;caps[j]=8-3*l-min({extra,2,7-3*l});}
  if(universal()){coarse++;continue;}
  expand(0,extra);
 }
 for(int m=9;m<=17;m++)byclass[m]+=failedClass[m];fclose(exc);
 printf("coarse-closed %d / %zu; signed universal-direction trials %llu\n",coarse,ms.size(),(unsigned long long)trials);
 for(int m=9;m<=17;m++)printf("m %d exact expanded %llu exact closed %llu no universal direction %llu affected classes %llu\n",m,
 (unsigned long long)tot[m],(unsigned long long)(tot[m]-fail[m]),(unsigned long long)fail[m],(unsigned long long)byclass[m]);
}
int main(){classify();screen();lifts();}
'''
with TemporaryDirectory(prefix="egz-exact-") as tmp:
    w=Path(tmp)
    (w/"s.cpp").write_text(src)
    t=time.monotonic()
    subprocess.run(["g++","-O3","-std=c++17","s.cpp","-o","s"],cwd=w,check=True)
    subprocess.run(["./s"],cwd=w,check=True)
    raw=(w/"exc.bin").read_bytes()
    assert len(raw)%11==0
    keys=sorted({raw[i:i+5] for i in range(0,len(raw),11)})
    payload=zlib.compress(raw,9)
    print("seconds",round(time.monotonic()-t,1),"remaining classes",len(keys),
          "compressed exact records bytes",len(payload))
    if len(payload)<=6000:
        print("EXACT11",base64.b85encode(payload).decode())
    else:
        print("CLASS5",base64.b85encode(zlib.compress(b"".join(keys),9)).decode())
        print("sample exact records", [list(raw[i:i+11]) for i in range(0,min(110,len(raw)),11)])
```
