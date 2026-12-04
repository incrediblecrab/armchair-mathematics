```python
from pathlib import Path
from tempfile import TemporaryDirectory
import base64, zlib, subprocess

# The 294 minimal one-ended-rainbow sector representatives from turn 9.
packed=r'''c-l2p-%A{46ctf)b=5Wg*tL~PDTYa~L>k+Uur_himMz##1}x}<mJWq%iq&;BjjcpqOuG_I)D1M?Kj35NL&@`WGnpE-PHpp(G_XjSiqS!eETM$nd(W4Bxy<+De&?Kf?%md@BKftxs71_&5fA+#r<meYBfh8V5Yq?c63u@DxaXGO-g^^63jsQpEmix!mdm~o#Qu)~l{Xr%!1?HcM*E96KfLAGp*FgA3HcAQYsC`PyWgdd=Vho!<-g#RbDqz<wGhV#xHs(fIIn$F)M~XTJ`bD{iGSk#Va3n>0C??}dOTQ3`EGn0zgbJsuTpu|GmO(bjIWglkD+4ZnGH(JIvb3a-VXwgvlh}Bf3gJkktgi~xA{k>;H7+WKK;8c`s6zb(S<jOr%QS_)AuVK#{ZH1!KL3afkw^?9tT@WA0wGKf^(S&^NAMLLd0XoRr-$~^KN!C-&cI*D`fqW7DQd3?_l<><WG;Ox`uV|x#&T+_p$!B-zE6dV{w~(v14pYzJv>W#7B#Or{K1yaWCOs4^#?omH(o)UC;ZfKK6g4OB2NxdVG%XTZUJo^wPK<iI&PT!C`o!_l~h!jQq|_Dfmcz%*F}99aHbp`cMgY%<y~ZbaII6vtzX7kI4N@spR4MbL{u#YgyNKCWb=LbFQ9!;m4gfm`A@?)lg0N+#29+sl+>nN#RR+tnxi;S*>@_eO`C3RA9d?ztqjV0=nol?#<N`9{ZWXJMIOWMPJk>5hmTp59ySal=la`xl(%H?CtcV4nIXE9-f9y5$L+hd=tjL)MIdIKJ)s=vfh^ag!EIsCS0iRxaKwYQM^yO2M}3@Rb%^V?NR!!@AM)m;*)hykCa!9sCkShU8j8FufbQFUFGP5Cgs}=)cqUiF1QWKr}*Z5b>9CPvE%k`=or7-REQXiZ)KP7eU(DJ&D3)_m)?w`Z+!Uqz{j_J*%LqHvsHpKPkyiFdKk%`g%N%y8P5zbAJmWhbdCGRdW3q}Twji?Gothp;np6q51-DKma#tW55kLlXogxDhr-{Wi~eS>?gjhU2de?`Bk4s}Z{6EOUs~>noVT9D@37w<FXo{4ear(}ty@nV@u%4v(D{8cwF{kZT+kQVDetJZ9p-ae@myH$sq>^C_r2v`m-i1&LT@_XmOD%53bXUII^#m0#ilW@EdLa6`OwF#j})5OH@7a!duHlwFCuw7^y9mj59EiHzq-XA!|Z?aoUS>fvrT#lpUHTx;f(0J9(s%C0eqQYp4D=mjYaoY_V|8+c$C3U+*qxT-P|vsqg=1&nF{I$>(;d3v5XTk-$*y{zx5RJJ=R_jUU}u0gsXhmUZ_^<GS?H~*_t|;pH0$Fgjecrp6iltb5j?;n4{kJ?337J^2004W7!cN_M@wTsv=p>l|m1hGxW|inJ<&5M{ErBiLox9)B1$&RrN`|?u3qWp2{lGeE|O>ma(!gbHtsk;dzi)#{64#&*Oi9@fzSS^-%B7+?)$1!7n0y!`!ia_|5zo^MY`2;pzN7{MMgbuRSijHOCNNj9~tuA88)kWBqM4*Qn3nmlVwznHOK)WB<~;1paotZF59?a-Q?V)OlOghwnw|SQkflas4+=OTS@$k7+$KX9d@%i)UER+k4z+tFEo;czaLH=P2^4|C43tNd30*tebURMSVuS8P<jBi~OmT6PsU1gw8(vX!#of;5#MtC!FYq6m+&u3f}(#y?l?6'''
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <map>
#include <set>
#include <vector>
using namespace std;
using W=uint64_t;
using T=array<W,60>;
using Cat=set<T>;
using R=array<int,6>; // left masks index, far a,b, far a,b masks, hub mask
using Q=array<int,5>;
using Piece=vector<R>;
int pc[16],cap[16],P[6][4],pm[6][16],gid[4][4],em[10][2],ei[16][16];
int fi[6][16][16];vector<int> H[6];bool le[10][10],ec[10][10];
W downright[6][16][10],dualright[6][5][10];
unsigned char off[4096][64];
vector<int> lev(int m){
 vector<int> v={m};if(pc[m]==1)for(int c=0;c<4;c++)if(!(m>>c&1))v.push_back(m|1<<c);
 v.push_back(15);return v;
}
void init(){
 for(int m=0;m<16;m++){pc[m]=__builtin_popcount(m);cap[m]=pc[m]>=3?15:m;}
 int e=0;for(int l:lev(2))for(int u:lev(5)){ei[u][l]=e;em[e][0]=u;em[e++][1]=l;}
 for(int i=0;i<10;i++)for(int j=0;j<10;j++){
  le[i][j]=ec[i][j]=true;for(int c=0;c<2;c++){
   le[i][j]&=!(em[i][c]&~em[j][c]);ec[i][j]&=cap[em[i][c]|em[j][c]]==15;
  }
 }
 int g=0;for(int a=1;a<4;a++)for(int b=1;b<4;b++)if(a!=b){
  int*p=P[g];p[0]=0;p[1]=a;p[2]=b;p[3]=6-a-b;gid[a][b]=g;
  for(int m=0;m<16;m++)for(int c=0;c<4;c++)if(m>>c&1)pm[g][m]|=1<<p[c];
  H[g]=lev(2|1<<a);
  for(int f=0;f<10;f++){
   fi[g][pm[g][em[f][0]]][pm[g][em[f][1]]]=f;
   for(int h=0;h<(int)H[g].size();h++)for(int j=0;j<10;j++){
    W bit=W(1)<<(10*h+j);
    for(int m=0;m<16;m++)if(le[j][f]&&!(H[g][h]&~m))downright[g][m][f]|=bit;
    for(int u=0;u<(int)H[g].size();u++)if(ec[j][f]&&cap[H[g][h]|H[g][u]]==15)
     dualright[g][u][f]|=bit;
   }
  }g++;
 }
 for(int j=0;j<4096;j++)for(int s=1;s<64;s++)
  off[j][s]=off[j][s&(s-1)]|1<<((j>>(2*__builtin_ctz(s)))&3);
}
void down(T&t){
 for(int g=0;g<6;g++)for(int f=0;f<10;f++)for(int e=0;e<10;e++)if(le[e][f])t[10*g+e]|=t[10*g+f];
}
bool sub(const T&a,const T&b){for(int i=0;i<60;i++)if(a[i]&~b[i])return false;return true;}
int wt(const T&t){int v=0;for(W w:t)v+=__builtin_popcountll(w);return v;}
Cat minimal(const Cat&c){
 vector<pair<int,const T*>> ord;for(auto&t:c)ord.push_back({wt(t),&t});
 sort(ord.begin(),ord.end(),[](auto&i,auto&j){return i.first<j.first;});
 Cat z;for(auto [w,t]:ord){
  bool keep=true;for(auto&a:z)if(sub(a,*t)){keep=false;break;}if(keep)z.insert(*t);
 }return z;
}
Piece prune(const set<R>&v){
 vector<pair<int,R>> ord;for(auto&r:v){
  int e=r[0];ord.push_back({pc[em[e][0]]+pc[em[e][1]]+pc[r[3]]+pc[r[4]]+pc[r[5]],r});
 }sort(ord.rbegin(),ord.rend());
 Piece z;for(auto &[w,r]:ord){
  bool keep=true;for(auto&s:z)if(r[1]==s[1]&&r[2]==s[2]&&le[r[0]][s[0]]&&
   !(r[3]&~s[3])&&!(r[4]&~s[4])&&!(r[5]&~s[5])){keep=false;break;}
  if(keep)z.push_back(r);
 }return z;
}
Piece sector(W code){
 int n=2;while(n*(n-1)/2<64-__builtin_clzll(code))n++;
 int adj[11]={},deg[11]={};for(int j=1;j<n;j++)for(int i=0;i<j;i++)
  if(code>>(j*(j-1)/2+i)&1){adj[i]|=1<<j;adj[j]|=1<<i;deg[i]++;deg[j]++;}
 set<R> u;for(int A=0;A<4;A++)for(int B=0;B<4;B++){
  int p[5]={2,1,0,A,B},bm[32]={};for(int s=1;s<32;s++)bm[s]=bm[s&(s-1)]|1<<p[__builtin_ctz(s)];
  int base[11];for(int i=0;i<n;i++)base[i]=bm[adj[i]&31];
  for(int j=0;j<(1<<(2*(n-5)));j++){
   bool ok=true;auto &m=off[j];for(int i=5;i<n;i++)if(pc[base[i]|m[adj[i]>>5]]<min(3,deg[i])){ok=false;break;}
   if(ok){int z[5];for(int i=0;i<5;i++)z[i]=cap[base[i]|m[adj[i]>>5]];
    u.insert({ei[z[1]][z[0]],A,B,z[3],z[4],z[2]});}
  }
 }return prune(u);
}
T project(const Piece&s){
 T t={};for(auto&r:s)if(r[1]&&r[2]&&r[1]!=r[2]){
  int g=gid[r[1]][r[2]];t[10*g+r[0]]|=downright[g][r[5]][fi[g][r[3]][r[4]]];
 }down(t);return t;
}
vector<Piece> unpack(const Cat&c){
 vector<Piece> out;for(auto&t:c){
  set<R> u;for(int i=0;i<60;i++)for(W w=t[i];w;w&=w-1){
   int g=i/10,j=__builtin_ctzll(w),f=j%10;
   u.insert({i%10,P[g][1],P[g][2],pm[g][em[f][0]],pm[g][em[f][1]],H[g][j/10]});
  }
  out.push_back(prune(u));assert(project(out.back())==t);
 }return out;
}
Cat join(const vector<Piece>&A,const vector<Piece>&B){
 map<Q,int>ids;vector<vector<pair<int,int>>> a;
 for(auto&p:A){a.emplace_back();for(auto&r:p){
  Q q={r[1],r[2],r[3],r[4],r[5]};int ix=ids.size();a.back().push_back({r[0],ids.emplace(q,ix).first->second});
 }}
 int n=B.size();vector<W> lut(ids.size()*6*n);
 for(auto &[q,i]:ids)for(int g=0;g<6;g++)for(int j=0;j<n;j++)for(auto&r:B[j])
  if(q[0]==P[g][r[1]]&&q[1]==P[g][r[2]]&&cap[q[2]|pm[g][r[3]]]==15&&cap[q[3]|pm[g][r[4]]]==15)
   lut[(i*6+g)*n+j]|=downright[g][cap[q[4]|pm[g][r[5]]]][r[0]];
 Cat c;for(auto&p:a)for(int j=0;j<n;j++){
  T t={};for(auto [e,q]:p)for(int g=0;g<6;g++)t[10*g+e]|=lut[(q*6+g)*n+j];
  down(t);c.insert(t);
 }return c;
}
pair<int,int> closures(const Cat&A,const Cat&B){
 int failures=0,least=1801;
 for(auto&t:B){
  T d={};for(int i=0;i<60;i++)for(W w=t[i];w;w&=w-1){
   int j=__builtin_ctzll(w),g=i/10;for(int e=0;e<10;e++)if(ec[e][i%10])
    d[g*10+e]|=dualright[g][j/10][j%10];
  }
  for(auto&u:A){int n=0;for(int i=0;i<60;i++)n+=__builtin_popcountll(u[i]&d[i]);
   failures+=n==0;least=min(least,n);}
 }return {failures,least};
}
int main(){
 init();FILE*f=fopen("g","rb");W w;vector<Piece>s;Cat singles;
 while(fread(&w,8,1,f)){s.push_back(sector(w));singles.insert(project(s.back()));}fclose(f);
 Cat one=minimal(singles),two=minimal(join(s,s));auto blocks=unpack(two);
 Cat three=minimal(join(blocks,unpack(one)));
 printf("base one/two/three: %zu %zu %zu\n",one.size(),two.size(),three.size());fflush(stdout);
 assert(one.size()==124&&two.size()==33&&three.size()==32);
 // E covers 1..r two-sector blocks. If E is unchanged after adjoining
 // all E x two products, induction covers every nonempty even path.
 Cat E=two;
 for(int r=1;r<=16;r++){
  auto even=closures(E,two),odd=closures(E,three);
  printf("r=%d E=%zu; even failures %d/%zu minimum overlap %d; odd failures %d/%zu minimum overlap %d\n",
   r,E.size(),even.first,E.size()*two.size(),even.second,odd.first,E.size()*three.size(),odd.second);
  Cat ext=join(unpack(E),blocks),pool=ext;pool.insert(E.begin(),E.end());Cat next=minimal(pool);
  printf("right-append products %zu, distinct %zu, union minima %zu, stable %d\n",
   E.size()*two.size(),ext.size(),next.size(),next==E);fflush(stdout);
  if(next==E||even.first||odd.first||next.size()>2000)break;
  E=move(next);
 }
}
'''
with TemporaryDirectory() as td:
    d=Path(td)
    data=zlib.decompress(base64.b85decode(packed))
    assert len(data)==294*8
    (d/'g').write_bytes(data)
    (d/'s.cpp').write_text(src)
    subprocess.run(['g++','-O3','-std=c++17','s.cpp','-o','s'],cwd=d,check=True)
    subprocess.run(['./s'],cwd=d,check=True)
```
