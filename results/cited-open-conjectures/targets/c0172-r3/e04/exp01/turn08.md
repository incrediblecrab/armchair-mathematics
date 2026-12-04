```python
from pathlib import Path
from tempfile import TemporaryDirectory
import base64,zlib,subprocess
packed='c-l2mO=}ZT6dl5JoTf=T)-)*+$ZBL30bTepi$-unh)`k&6x^sVt0GY*)zYGvZd6i8OEnAsLVkklF~mWNW{_GCL<m71rHMlpCAbjZyXQHZ!~Ht<-1EllZiT9%C}#KSW_53x<MVQ7;kshh75dD64*2IZ@FcE=36A$$AN3hgzr4A$XDR0QsPn-%$LG$Vubu@yj+Vo-HxzT+N`c2sN!~Q@-8Ax%ihjAT-kKuxV)Q-pF&7k2|7-l$vs6wBJ#W82&!G;!H*$VsRfUeU<d+!jBx(Nv_8&!4QeQOzUE3P^9yJ92T8#Z;ceOHK<n>ng+2H7%ltsZ@ds3$Uam4+}^ZM7YE9(7&ZK@x+gCz7oAJ1#ZA7kHPL&N_4gse9;su%n7BEG}G6TO1&C_PK)ve_)fJ4v1}f5oMcZ!jy7^h5d=M0401<L<y^bEGF{6R+1R>5^|(+~;gbomX_}qlLZ==;U!#g}*O_PH&y5avr|;L*jer<38`3EsPTSC|@beoKkStzL6#$Jj0YR{Q4x&d&-&_n`6xyWS1#U<wd^6G;w$E1MfHL;r;sVP!~RU7bd&HH^;YFf%5GUy@xw&B=dsDV)?to^IF`?`^itom%gl9$13i^eHSOq4A<$@tYYUDk8j&7#pnC}kp7RrZT~jVM?N_<M)%Pi#nvDv;sqPLD<!65PqA|odjx-Q5AQtc$#>@bi^PAP33OgapDzKu%;F@^=baVX3Ll6&-j9Tj{O<P8Ysx>-eFRP'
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
using Bits=array<W,29>;
using R=array<int,6>; // group, then five capped masks
int cap(int x){return __builtin_popcount((unsigned)x)>=3?15:x;}
vector<int> levels(int b){
 vector<int> v={b};
 if(__builtin_popcount((unsigned)b)==1)
  for(int c=0;c<4;c++)if(!(b>>c&1))v.push_back(b|1<<c);
 v.push_back(15);return v;
}
const int N=1800;
vector<R> rec;
map<R,int> pos;
int P[6][4],pm[6][16],gid[4][4];
Bits dn[N],dual[N]; vector<int> upper[N];
short mul[N][N];
void init(){
 int g=0;for(int a=1;a<4;a++)for(int b=1;b<4;b++)if(a!=b){
  int*p=P[g];p[0]=0;p[1]=a;p[2]=b;p[3]=6-a-b;gid[a][b]=g;
  for(int m=0;m<16;m++)for(int c=0;c<4;c++)if(m>>c&1)pm[g][m]|=1<<p[c];
  for(int l:levels(2))for(int u:levels(5))for(int h:levels(2|(1<<a)))
   for(int t:levels(1|(1<<b)))for(int r:levels(1<<a)){
    R v={g,l,u,h,t,r};pos[v]=rec.size();rec.push_back(v);
   }
  g++;
 }
 assert(rec.size()==N);
 for(int i=0;i<N;i++)for(int j=0;j<N;j++){
  const R &L=rec[i],&S=rec[j];int g=L[0],h=S[0];
  if(g==h){
   bool le=true,ok=true;int diff=0;
   for(int k=1;k<=5;k++){
    le&=(L[k]&S[k])==S[k];ok&=cap(L[k]|S[k])==15;diff+=L[k]!=S[k];
   }
   if(le){
    dn[i][j/64]|=W(1)<<(j%64);
    if(diff==1)upper[j].push_back(i);
   }
   if(ok)dual[i][j/64]|=W(1)<<(j%64);
  }
  int *m=pm[g];
  if(cap(L[4]|m[S[2]])!=15||cap(L[5]|m[S[1]])!=15){mul[i][j]=-1;continue;}
  int k=gid[P[g][P[h][1]]][P[g][P[h][2]]];
  mul[i][j]=pos.at({k,L[1],L[2],cap(L[3]|m[S[3]]),m[S[4]],m[S[5]]});
 }
}
struct Tab{Bits bits={},opp={};vector<int> mx; vector<W> word;int wt=0;};
Tab finish(Bits exact,vector<W> word){
 Tab t;t.word=word;
 for(int h=0;h<29;h++)for(W w=exact[h];w;w&=w-1){
  int i=h*64+__builtin_ctzll(w);
  for(int k=0;k<29;k++)t.bits[k]|=dn[i][k];
 }
 for(W w:t.bits)t.wt+=__builtin_popcountll(w);
 for(int h=0;h<29;h++)for(W w=exact[h];w;w&=w-1){
  int i=h*64+__builtin_ctzll(w);bool maximal=true;
  for(int j:upper[i])if(t.bits[j/64]>>(j%64)&1){maximal=false;break;}
  if(maximal){t.mx.push_back(i);for(int k=0;k<29;k++)t.opp[k]|=dual[i][k];}
 }return t;
}
Tab sector(W edges){
 int n=2;while(n*(n-1)/2<64-__builtin_clzll(edges))n++;
 int adj[11]={},deg[11]={};
 for(int j=1;j<n;j++)for(int i=0;i<j;i++)if(edges>>(j*(j-1)/2+i)&1){
  adj[i]|=1<<j;adj[j]|=1<<i;deg[i]++;deg[j]++;
 }
 Bits exact={};
 for(int g=0;g<6;g++){
  int p[11]={2,1,0,P[g][1],P[g][2]};
  for(int e=0;e<(1<<(2*(n-5)));e++){
   for(int i=5;i<n;i++)p[i]=(e>>(2*(i-5)))&3;
   R r={g};bool ok=true;
   for(int i=n-1;i>=0;i--){
    int z=0;for(int s=adj[i];s;s&=s-1)z|=1<<p[__builtin_ctz(s)];
    if(i<5)r[i+1]=cap(z);
    else if(__builtin_popcount((unsigned)z)<min(3,deg[i])){ok=false;break;}
   }
   if(ok){int i=pos.at(r);exact[i/64]|=W(1)<<(i%64);}
  }
 }return finish(exact,{edges});
}
bool subset(const Bits&a,const Bits&b){
 for(int i=0;i<29;i++)if(a[i]&~b[i])return false;return true;
}
bool close(const Tab&a,const Tab&b){
 for(int i=0;i<29;i++)if(a.bits[i]&b.opp[i])return true;return false;
}
vector<Tab> step(const vector<Tab>& A,const vector<Tab>&B){
 set<Bits> keys;vector<Tab> candidates;
 for(auto &a:A)for(auto &b:B){
  Bits exact={};
  for(int i:a.mx)for(int j:b.mx){int k=mul[i][j];if(k>=0)exact[k/64]|=W(1)<<(k%64);}
  vector<W> word=a.word;word.insert(word.end(),b.word.begin(),b.word.end());
  Tab t=finish(exact,word);
  if(keys.insert(t.bits).second)candidates.push_back(move(t));
 }
 sort(candidates.begin(),candidates.end(),[](auto&a,auto&b){return a.wt<b.wt;});
 vector<Tab> mini;
 for(auto&t:candidates){
  bool minimal=true;for(auto&m:mini)if(subset(m.bits,t.bits)){minimal=false;break;}
  if(minimal)mini.push_back(move(t));
 }
 printf("products %zu unique %zu minimal %zu weights %d..%d\n",A.size()*B.size(),keys.size(),mini.size(),mini.front().wt,mini.back().wt);fflush(stdout);
 return mini;
}
void test(const vector<Tab>&A,const vector<Tab>&B){
 long long f=0;for(auto &a:A)for(auto &b:B)if(!close(a,b)){
  if(++f<=2){printf(" failed forward codes");for(W w:a.word)printf(" %llu",(unsigned long long)w);
   printf(" | opposite traversal codes");for(W w:b.word)printf(" %llu",(unsigned long long)w);puts("");}
 }
 printf("length %zu rainbow failed minimal closes %lld of %zu\n",A[0].word.size()+B[0].word.size(),f,A.size()*B.size());fflush(stdout);
}
int main(){
 init();FILE*f=fopen("g","rb");W w;vector<Tab>A;
 while(fread(&w,8,1,f))A.push_back(sector(w));fclose(f);
 assert(A.size()==124);printf("first sizes %d %d %d\n",A[0].wt,A[1].wt,A[2].wt);
 auto B=step(A,A);test(A,B);test(B,B);
 if(B.size()<=3000){auto C=step(B,A);test(B,C);}
}
'''
with TemporaryDirectory() as td:
    d=Path(td)
    (d/'g').write_bytes(zlib.decompress(base64.b85decode(packed)))
    (d/'a.cpp').write_text(src)
    subprocess.run(['g++','-std=c++17','-O3','a.cpp','-o','a'],cwd=d,check=True)
    subprocess.run(['./a'],cwd=d,check=True)
```
