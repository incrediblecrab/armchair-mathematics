```python
from array import array
from functools import cache
from pathlib import Path
from tempfile import TemporaryDirectory
import base64,zlib,subprocess,collections

def E(i,j):
    if i>j:i,j=j,i
    return 1<<(j*(j-1)//2+i)
def trans(gs,I):
    if I==list(range(len(I))):return gs
    bits=[E(I[i],I[j]) for j in range(len(I)) for i in range(j)]
    ts=[]
    for h in range(0,len(bits),8):
        t=[0]
        for b in bits[h:h+8]:t += [v|b for v in t]
        ts.append(t)
    out=array('Q')
    for g in gs:
        v=0
        for t in ts:v|=t[g&255];g>>=8
        out.append(v)
    return out
@cache
def disks(n,p):
    if p==2:return (1,) if n==2 else ()
    root=E(0,p-1);out=array('Q')
    if n>p:out.extend(g|root for g in disks(n,p+1) if not g&root)
    for t in range(1,p-1):
        for j in range(n-p+1):
            A,B=disks(t+1+j,t+1),disks(n-t-j,p-t)
            if A and B:
                L=trans(A,[*range(t+1),*range(p,p+j)])
                R=trans(B,[*range(t,p),*range(p+j,n)])
                for a in L:out.extend((a|root)|b for b in R)
    return out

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
using W=uint64_t;using T=array<W,60>;using R=array<int,6>;using Q=array<int,5>;
int P[6][4],pm[6][16],eid[16][16],em[10][2],cap[16],pop[16],grp[4][4];
int hindex[6][16],findex_[6][16][16];
bool le[10][10],ec[10][10];vector<int> H[6];W outbits[6][16][10];
unsigned char om[4096][64];
vector<int> levels(int m){
 vector<int>v={m};if(pop[m]==1)for(int c=0;c<4;c++)if(!(m>>c&1))v.push_back(m|1<<c);
 v.push_back(15);return v;
}
void init(){
 for(int m=0;m<16;m++){pop[m]=__builtin_popcount(m);cap[m]=pop[m]>=3?15:m;}
 int e=0;for(int b:levels(2))for(int a:levels(5)){eid[a][b]=e;em[e][0]=a;em[e++][1]=b;}
 for(int e=0;e<10;e++)for(int f=0;f<10;f++){
  le[e][f]=ec[e][f]=true;
  for(int j=0;j<2;j++){le[e][f]&=!(em[e][j]&~em[f][j]);ec[e][f]&=cap[em[e][j]|em[f][j]]==15;}
 }
 int g=0;for(int a=1;a<4;a++)for(int b=1;b<4;b++)if(a!=b){
  int*p=P[g];p[0]=0;p[1]=a;p[2]=b;p[3]=6-a-b;grp[a][b]=g;
  for(int m=0;m<16;m++)for(int c=0;c<4;c++)if(m>>c&1)pm[g][m]|=1<<p[c];
  H[g]=levels(2|(1<<a));for(int h=0;h<(int)H[g].size();h++)hindex[g][H[g][h]]=h;
  for(int f=0;f<10;f++)findex_[g][pm[g][em[f][0]]][pm[g][em[f][1]]]=f;
  for(int m=0;m<16;m++)for(int f=0;f<10;f++)for(int h=0;h<(int)H[g].size();h++)
   if(!(H[g][h]&~m))for(int j=0;j<10;j++)if(le[j][f])outbits[g][m][f]|=W(1)<<(10*h+j);
  g++;
 }
 for(int j=0;j<4096;j++)for(int s=1;s<64;s++)om[j][s]=om[j][s&(s-1)]|1<<((j>>(2*__builtin_ctz(s)))&3);
}
void down(T&t){for(int g=0;g<6;g++)for(int f=0;f<10;f++)for(int e=0;e<10;e++)if(le[e][f])t[10*g+e]|=t[10*g+f];}
template<class F> void visit(W code,bool rainbow,F fun){
 int n=2;while(n*(n-1)/2<64-__builtin_clzll(code))n++;
 int local[11]={},outer[11]={},deg[11]={};
 for(int j=1;j<n;j++)for(int i=0;i<j;i++)if(code>>(j*(j-1)/2+i)&1){
  local[i]|=1<<j;local[j]|=1<<i;deg[i]++;deg[j]++;
 }
 for(int i=0;i<n;i++){outer[i]=local[i]&31;local[i]>>=5;}
 for(int A=0;A<4;A++)for(int B=0;B<4;B++){
  if(rainbow&&(!A||!B||A==B))continue;
  int p[5]={2,1,0,A,B},bm[32]={},b[11];for(int s=1;s<32;s++)bm[s]=bm[s&(s-1)]|1<<p[__builtin_ctz(s)];
  for(int i=0;i<n;i++)b[i]=bm[outer[i]];
  for(int j=0;j<1<<(2*(n-5));j++){
   bool ok=true;auto &m=om[j];
   for(int i=5;i<n;i++)if(pop[b[i]|m[local[i]]]<min(3,deg[i])){ok=false;break;}
   if(!ok)continue;
   int z[5];for(int i=0;i<5;i++)z[i]=cap[b[i]|m[local[i]]];
   if(fun(R{eid[z[1]][z[0]],A,B,z[3],z[4],z[2]}))return;
  }
 }
}
bool dom(const R&r,const R&s){return r[1]==s[1]&&r[2]==s[2]&&le[r[0]][s[0]]&&
 !(r[3]&~s[3])&&!(r[4]&~s[4])&&!(r[5]&~s[5]);}
bool sub(const T&a,const T&b){for(int i=0;i<60;i++)if(a[i]&~b[i])return false;return true;}
bool close(const T&a,const T&d){for(int i=0;i<60;i++)if(a[i]&d[i])return true;return false;}
T dual(const T&t){
 T z={};for(int i=0;i<60;i++)for(W w=t[i];w;w&=w-1){
  int j=__builtin_ctzll(w),g=i/10;W v=0;
  for(int h=0;h<(int)H[g].size();h++)if(cap[H[g][h]|H[g][j/10]]==15)
   for(int f=0;f<10;f++)if(ec[j%10][f])v|=W(1)<<(10*h+f);
  for(int e=0;e<10;e++)if(ec[e][i%10])z[10*g+e]|=v;
 }return z;
}
int main(){
 init();FILE*f=fopen("representatives","rb");W w;vector<W>codes;
 vector<vector<R>> s;vector<T> one;
 while(fread(&w,8,1,f)){
  codes.push_back(w);set<R>uniq;T t={};
  visit(w,false,[&](const R&r){
   uniq.insert(r);int a=r[1],b=r[2];if(a&&b&&a!=b){
    int g=grp[a][b];t[10*g+r[0]]|=outbits[g][r[5]][findex_[g][r[3]][r[4]]];
   }return false;
  });down(t);one.push_back(t);s.emplace_back();
  for(auto&r:uniq){
   bool keep=true;for(auto&v:uniq)if(v!=r&&dom(r,v)){keep=false;break;}
   if(keep)s.back().push_back(r);
  }
 }fclose(f);
 int n=s.size();assert(n==294);
 map<Q,int>ids;vector<vector<pair<int,int>>> a(n);
 for(int j=0;j<n;j++)for(auto&r:s[j]){
  Q q={r[1],r[2],r[3],r[4],r[5]};int ix=ids.size();a[j].push_back({r[0],ids.emplace(q,ix).first->second});
 }
 vector<W> lut(ids.size()*6*n);
 for(auto &[q,i]:ids)for(int g=0;g<6;g++)for(int j=0;j<n;j++)for(auto&r:s[j])
  if(q[0]==P[g][r[1]]&&q[1]==P[g][r[2]]&&cap[q[2]|pm[g][r[3]]]==15&&cap[q[3]|pm[g][r[4]]]==15)
   lut[(i*6+g)*n+j]|=outbits[g][cap[q[4]|pm[g][r[5]]]][r[0]];
 map<T,pair<int,int>> two;
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){
  T t={};for(auto [e,q]:a[i])for(int g=0;g<6;g++)t[10*g+e]|=lut[(q*6+g)*n+j];
  down(t);two.emplace(t,make_pair(i,j));
 }
 vector<T> crit;
 int nmin=0;for(auto &[t,ij]:two){
  bool minimal=true;for(auto &[u,_]:two)if(t!=u&&sub(u,t)){minimal=false;break;}
  if(!minimal)continue;nmin++;T d=dual(t);
  if(any_of(one.begin(),one.end(),[&](const T&u){return !close(u,d);})){
   crit.push_back(d);
   printf("critical two-piece path (left anchored inward, right anchored inward): %llu %llu\n",
    (unsigned long long)codes[ij.first],(unsigned long long)codes[ij.second]);
  }
 }
 printf("minimal two-piece paths %d; critical %zu\n",nmin,crit.size());fflush(stdout);
 assert(nmin==33&&crit.size()<=16);
 unsigned full=(1u<<crit.size())-1,good[60][50]={};
 for(int i=0;i<60;i++)for(int j=0;j<50;j++)for(int k=0;k<(int)crit.size();k++)
  if(crit[k][i]>>j&1)good[i][j]|=1u<<k;
 f=fopen("all","rb");FILE*out=fopen("bad","wb");
 while(fread(&w,8,1,f)){
  unsigned have=0;
  visit(w,true,[&](const R&r){
   int g=grp[r[1]][r[2]],f=findex_[g][r[3]][r[4]];
   have|=good[10*g+r[0]][10*hindex[g][r[5]]+f];return have==full;
  });
  if(have!=full){fwrite(&w,8,1,out);unsigned miss=full^have;fwrite(&miss,4,1,out);}
 }fclose(out);fclose(f);
}
'''
with TemporaryDirectory() as td:
    import struct
    d=Path(td)
    (d/'representatives').write_bytes(zlib.decompress(base64.b85decode(packed)))
    bad=sum(E(i,j) for j in range(5) for i in range(j-1))
    with (d/'all').open('wb') as f:
        for n in range(6,12):
            for p in range(6,n+1):
                array('Q',(g for g in disks(n,p) if not g&bad)).tofile(f)
    (d/'filter.cpp').write_text(src)
    subprocess.run(['g++','-std=c++17','-O3','filter.cpp','-o','filter'],cwd=d,check=True)
    subprocess.run(['./filter'],cwd=d,check=True)
    residual=list(struct.iter_unpack('<QI',(d/'bad').read_bytes()))
    print("single sectors that can fail a fixed two-rainbow cut:",len(residual))
    print("missing-critical-path masks:",collections.Counter(k for g,k in residual))
    print("all graph-code samples:",residual[:20])
    if len(residual)<=400:
        print("all residual graph codes, little-endian uint64 zlib/base85:",base64.b85encode(zlib.compress(b''.join(struct.pack('<Q',g) for g,k in residual),9)).decode())
```
