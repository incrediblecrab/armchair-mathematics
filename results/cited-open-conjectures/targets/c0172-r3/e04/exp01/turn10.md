```python
from pathlib import Path
from tempfile import TemporaryDirectory
import base64, zlib, subprocess

packed = r'''c-l2p-%A{46ctf)b=5Wg*tL~PDTYa~L>k+Uur_himMz##1}x}<mJWq%iq&;BjjcpqOuG_I)D1M?Kj35NL&@`WGnpE-PHpp(G_XjSiqS!eETM$nd(W4Bxy<+De&?Kf?%md@BKftxs71_&5fA+#r<meYBfh8V5Yq?c63u@DxaXGO-g^^63jsQpEmix!mdm~o#Qu)~l{Xr%!1?HcM*E96KfLAGp*FgA3HcAQYsC`PyWgdd=Vho!<-g#RbDqz<wGhV#xHs(fIIn$F)M~XTJ`bD{iGSk#Va3n>0C??}dOTQ3`EGn0zgbJsuTpu|GmO(bjIWglkD+4ZnGH(JIvb3a-VXwgvlh}Bf3gJkktgi~xA{k>;H7+WKK;8c`s6zb(S<jOr%QS_)AuVK#{ZH1!KL3afkw^?9tT@WA0wGKf^(S&^NAMLLd0XoRr-$~^KN!C-&cI*D`fqW7DQd3?_l<><WG;Ox`uV|x#&T+_p$!B-zE6dV{w~(v14pYzJv>W#7B#Or{K1yaWCOs4^#?omH(o)UC;ZfKK6g4OB2NxdVG%XTZUJo^wPK<iI&PT!C`o!_l~h!jQq|_Dfmcz%*F}99aHbp`cMgY%<y~ZbaII6vtzX7kI4N@spR4MbL{u#YgyNKCWb=LbFQ9!;m4gfm`A@?)lg0N+#29+sl+>nN#RR+tnxi;S*>@_eO`C3RA9d?ztqjV0=nol?#<N`9{ZWXJMIOWMPJk>5hmTp59ySal=la`xl(%H?CtcV4nIXE9-f9y5$L+hd=tjL)MIdIKJ)s=vfh^ag!EIsCS0iRxaKwYQM^yO2M}3@Rb%^V?NR!!@AM)m;*)hykCa!9sCkShU8j8FufbQFUFGP5Cgs}=)cqUiF1QWKr}*Z5b>9CPvE%k`=or7-REQXiZ)KP7eU(DJ&D3)_m)?w`Z+!Uqz{j_J*%LqHvsHpKPkyiFdKk%`g%N%y8P5zbAJmWhbdCGRdW3q}Twji?Gothp;np6q51-DKma#tW55kLlXogxDhr-{Wi~eS>?gjhU2de?`Bk4s}Z{6EOUs~>noVT9D@37w<FXo{4ear(}ty@nV@u%4v(D{8cwF{kZT+kQVDetJZ9p-ae@myH$sq>^C_r2v`m-i1&LT@_XmOD%53bXUII^#m0#ilW@EdLa6`OwF#j})5OH@7a!duHlwFCuw7^y9mj59EiHzq-XA!|Z?aoUS>fvrT#lpUHTx;f(0J9(s%C0eqQYp4D=mjYaoY_V|8+c$C3U+*qxT-P|vsqg=1&nF{I$>(;d3v5XTk-$*y{zx5RJJ=R_jUU}u0gsXhmUZ_^<GS?H~*_t|;pH0$Fgjecrp6iltb5j?;n4{kJ?337J^2004W7!cN_M@wTsv=p>l|m1hGxW|inJ<&5M{ErBiLox9)B1$&RrN`|?u3qWp2{lGeE|O>ma(!gbHtsk;dzi)#{64#&*Oi9@fzSS^-%B7+?)$1!7n0y!`!ia_|5zo^MY`2;pzN7{MMgbuRSijHOCNNj9~tuA88)kWBqM4*Qn3nmlVwznHOK)WB<~;1paotZF59?a-Q?V)OlOghwnw|SQkflas4+=OTS@$k7+$KX9d@%i)UER+k4z+tFEo;czaLH=P2^4|C43tNd30*tebURMSVuS8P<jBi~OmT6PsU1gw8(vX!#of;5#MtC!FYq6m+&u3f}(#y?l?6'''
src = r'''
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
using Q=array<int,5>; // inner colors a,b; inner masks a,b; hub mask
using R=array<int,6>; // outer state e followed by Q
using Piece=vector<R>;
using Catalog=map<T,vector<int>>;
int pm[6][16],P[6][4],ip[6][4],cap[16],em[10][2],ei[16][16];
bool le[10][10],ec[10][10];
vector<int> H[6];
W rightbits[6][16][10];
int pc(int v){return __builtin_popcount((unsigned)v);}
vector<int> lev(int b){
 vector<int> v={b};if(pc(b)==1)for(int c=0;c<4;c++)if(!(b>>c&1))v.push_back(b|1<<c);
 v.push_back(15);return v;
}
void init(){
 for(int i=0;i<16;i++)cap[i]=pc(i)>=3?15:i;
 int e=0;for(int l:lev(2))for(int u:lev(5)){ei[u][l]=e;em[e][0]=u;em[e++][1]=l;}
 for(int e=0;e<10;e++)for(int f=0;f<10;f++){
  le[e][f]=ec[e][f]=true;
  for(int j=0;j<2;j++){
   le[e][f]&=(em[e][j]&em[f][j])==em[e][j];
   ec[e][f]&=cap[em[e][j]|em[f][j]]==15;
  }
 }
 int g=0;for(int a=1;a<4;a++)for(int b=1;b<4;b++)if(a!=b){
  int*p=P[g];p[0]=0;p[1]=a;p[2]=b;p[3]=6-a-b;
  for(int c=0;c<4;c++)ip[g][p[c]]=c;
  for(int m=0;m<16;m++)for(int c=0;c<4;c++)if(m>>c&1)pm[g][m]|=1<<p[c];
  H[g]=lev(2|(1<<a));
  for(int m=0;m<16;m++)for(int f=0;f<10;f++)for(int h=0;h<(int)H[g].size();h++)
   if((H[g][h]&m)==H[g][h])for(int j=0;j<10;j++)if(le[j][f])
    rightbits[g][m][f]|=W(1)<<(10*h+j);
  g++;
 }
}
int weight(const T&t){int w=0;for(W a:t)w+=__builtin_popcountll(a);return w;}
void down(T&t){
 for(int g=0;g<6;g++)for(int f=0;f<10;f++)for(int e=0;e<10;e++)
  if(le[e][f])t[10*g+e]|=t[10*g+f];
}
Piece prune(const set<R>& unique){
 vector<R> v(unique.begin(),unique.end());
 auto wt=[](const R&r){return pc(em[r[0]][0])+pc(em[r[0]][1])+pc(r[3])+pc(r[4])+pc(r[5]);};
 sort(v.begin(),v.end(),[&](auto &a,auto &b){return wt(a)>wt(b);});
 Piece z;
 for(auto&r:v){
  bool keep=true;for(auto&s:z)if(r[1]==s[1]&&r[2]==s[2]&&le[r[0]][s[0]]&&
   (r[3]&s[3])==r[3]&&(r[4]&s[4])==r[4]&&(r[5]&s[5])==r[5]){keep=false;break;}
  if(keep)z.push_back(r);
 }
 return z;
}
Piece sector(W code){
 int n=2;while(n*(n-1)/2<64-__builtin_clzll(code))n++;
 int adj[11]={},deg[11]={};for(int j=1;j<n;j++)for(int i=0;i<j;i++)
  if(code>>(j*(j-1)/2+i)&1){adj[i]|=1<<j;adj[j]|=1<<i;deg[i]++;deg[j]++;}
 set<R> unique;
 for(int A=0;A<4;A++)for(int B=0;B<4;B++){
  int p[5]={2,1,0,A,B},bm[32]={};for(int s=1;s<32;s++)bm[s]=bm[s&(s-1)]|1<<p[__builtin_ctz(s)];
  for(int j=0;j<1<<(2*(n-5));j++){
   int om[64]={},z[11];for(int s=1;s<(1<<(n-5));s++)om[s]=om[s&(s-1)]|1<<((j>>(2*__builtin_ctz(s)))&3);
   bool ok=true;for(int i=n-1;i>=0;i--){
    z[i]=cap[bm[adj[i]&31]|om[adj[i]>>5]];
    if(i>=5 && pc(z[i])<min(3,deg[i])){ok=false;break;}
   }
   if(ok)unique.insert({ei[z[1]][z[0]],A,B,z[3],z[4],z[2]});
  }
 }
 return prune(unique);
}
T project(const Piece&a){
 T t={};for(auto&r:a)for(int g=0;g<6;g++)if(r[1]==P[g][1]&&r[2]==P[g][2]){
  int f=0;while(f<10&&(pm[g][em[f][0]]!=r[3]||pm[g][em[f][1]]!=r[4]))f++;
  assert(f<10);t[10*g+r[0]]|=rightbits[g][r[5]][f];
 }down(t);return t;
}
Piece unpack(const T&t){
 set<R>u;for(int i=0;i<60;i++)for(W w=t[i];w;w&=w-1){
  int j=__builtin_ctzll(w),g=i/10,f=j%10;
  u.insert({i%10,P[g][1],P[g][2],pm[g][em[f][0]],pm[g][em[f][1]],H[g][j/10]});
 }return prune(u);
}
Catalog minimal(const Catalog&c){
 vector<pair<int,const T*>> ord;for(auto &[t,w]:c)ord.push_back({weight(t),&t});
 stable_sort(ord.begin(),ord.end(),[](auto&a,auto&b){return a.first<b.first;});
 Catalog m;
 for(auto &[wt,p]:ord){
  bool keep=true;
  for(auto &[t,w]:m){bool sub=true;for(int i=0;i<60;i++)if(t[i]&~(*p)[i]){sub=false;break;}if(sub){keep=false;break;}}
  if(keep)m[*p]=c.at(*p);
 }
 printf("unique %zu minima %zu min weight %d\n",c.size(),m.size(),ord.front().first);fflush(stdout);
 return m;
}
// Two paths meet at their free ends; the right path is traversed backwards.
Catalog join(const vector<Piece>&A,const vector<vector<int>>&wa,const vector<Piece>&B,const vector<vector<int>>&wb){
 vector<vector<pair<int,int>>> a;map<Q,int> ids;
 for(auto&p:A){
  a.emplace_back();for(auto&r:p){Q q={r[1],r[2],r[3],r[4],r[5]};int ix=ids.size();
   a.back().push_back({r[0],ids.emplace(q,ix).first->second});}
 }
 vector<W> lut(ids.size()*6*B.size());
 auto at=[&](int i,int g,int j)->W&{return lut[(i*6+g)*B.size()+j];};
 for(auto &[q,i]:ids)for(int g=0;g<6;g++)for(int j=0;j<(int)B.size();j++)for(auto&r:B[j]){
  if(q[0]!=P[g][r[1]]||q[1]!=P[g][r[2]]||
     cap[q[2]|pm[g][r[3]]]!=15||cap[q[3]|pm[g][r[4]]]!=15)continue;
  at(i,g,j)|=rightbits[g][cap[q[4]|pm[g][r[5]]]][r[0]];
 }
 Catalog c;
 for(int i=0;i<(int)a.size();i++)for(int j=0;j<(int)B.size();j++){
  T t={};for(auto [e,q]:a[i])for(int g=0;g<6;g++)t[10*g+e]|=at(q,g,j);
  down(t);
  if(!c.count(t)){vector<int> w=wa[i];for(auto k=wb[j].rbegin();k!=wb[j].rend();k++)w.push_back(-*k);c[t]=w;}
 }
 printf("products %zu ",A.size()*B.size());return minimal(c);
}
T dual(const T&t){
 T z={};for(int i=0;i<60;i++)for(W w=t[i];w;w&=w-1){
  int b=__builtin_ctzll(w),h=b/10,r=b%10,g=i/10;
  W compatible=0;
  for(int k=0;k<(int)H[g].size();k++)if(cap[H[g][h]|H[g][k]]==15)
   for(int f=0;f<10;f++)if(ec[r][f])compatible|=W(1)<<(10*k+f);
  for(int e=0;e<10;e++)if(ec[i%10][e])z[10*g+e]|=compatible;
 }return z;
}
void test(const Catalog&A,const Catalog&B){
 int failures=0;for(auto &[t,w]:B){
  T d=dual(t);
  for(auto &[u,v]:A){
   bool ok=false;for(int i=0;i<60;i++)if(u[i]&d[i]){ok=true;break;}
   if(!ok&&++failures<=3){printf(" failed signed word:");for(int a:v)printf(" %d",a);
    for(auto k=w.rbegin();k!=w.rend();k++)printf(" %d",-*k);puts("");}
  }
 }
 printf("length %zu failed closes %d of %zu\n",A.begin()->second.size()+B.begin()->second.size(),failures,A.size()*B.size());fflush(stdout);
}
int main(){
 init();FILE*f=fopen("g","rb");W w;vector<Piece>s;vector<vector<int>> ws;Catalog raw;
 while(fread(&w,8,1,f)){
  s.push_back(sector(w));ws.push_back({(int)s.size()});raw.emplace(project(s.back()),ws.back());
 }fclose(f);assert(s.size()==294);
 auto one=minimal(raw);assert(one.size()==124);
 auto two=join(s,ws,s,ws);test(one,two);test(two,two);
 vector<Piece>x,y;vector<vector<int>> wx,wy;
 for(auto &[t,v]:two){x.push_back(unpack(t));assert(project(x.back())==t);wx.push_back(v);}
 for(auto &[t,v]:one){y.push_back(unpack(t));assert(project(y.back())==t);wy.push_back(v);}
 auto three=join(x,wx,y,wy);test(two,three);
}
'''
with TemporaryDirectory() as td:
    d=Path(td)
    data=zlib.decompress(base64.b85decode(packed))
    assert len(data)==294*8
    (d/'g').write_bytes(data)
    (d/'t.cpp').write_text(src)
    subprocess.run(['g++','-std=c++17','-O3','t.cpp','-o','t'],cwd=d,check=True)
    subprocess.run(['./t'],cwd=d,check=True)
```
