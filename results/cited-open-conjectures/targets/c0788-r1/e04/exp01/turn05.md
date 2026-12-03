```python
import itertools as it
import numpy as np
import subprocess, tempfile, shutil
from pathlib import Path

F=(1<<25)-1
lo=[sum(1<<p for p in range(25) if p%5<5-x) for x in range(5)]
def shift(w,p):
    x,y=p%5,5*(p//5)
    v=((w&lo[x])<<x)|((w&(F^lo[x]))>>(5-x))
    return ((v<<y)&F)|(v>>(25-y))
def dp(w):
    d=[1]+[0]*w.bit_count()
    for i,p in enumerate((p for p in range(25) if w>>p&1),1):
        for j in range(i,0,-1): d[j]|=shift(d[j-1],p)
    return d
def aper(w):
    return w.bit_count()%5!=0 or all(shift(w,p)!=w for p in (1,5,6,7,8,9))
perm=np.array([[(a*(p%5)+b*(p//5)+u)%5+5*((c*(p%5)+d*(p//5)+v)%5)
                for p in range(25)] for a,b,c,d in it.product(range(5),repeat=4)
               if (a*d-b*c)%5 for u,v in it.product(range(5),repeat=2)],dtype=np.uint32)
lut=np.zeros((5,32,12000),dtype=np.uint32)
for k in range(5):
    for w in range(1,32):
        b=w&-w
        lut[k,w]=lut[k,w^b]|(np.uint32(1)<<perm[:,5*k+b.bit_length()-1])
def orbit(w):
    return lut[0,w&31]|lut[1,(w>>5)&31]|lut[2,(w>>10)&31]|lut[3,(w>>15)&31]|lut[4,w>>20]
R=[[0]]
seen=np.zeros(1<<25,dtype=bool);seen[0]=1
for m in range(1,9):
    roots=[]
    for w in R[-1]:
        for p in range(25):
            z=w|1<<p
            if z!=w and not seen[z]:
                o=orbit(z);seen[o]=1;roots.append(int(o.min()))
    R.append(roots)
lines=[[sum(1<<p for p in range(25) if (a*(p%5)+b*(p//5))%5==h)
        for h in range(5)] for a,b in [(0,1)]+[(1,b) for b in range(5)]]
inp=[]
types=[]
for m in range(1,9):
    ds=[dp(w) for w in R[m]]
    for j in range(m//2+1):
        W={int(orbit(d[j]).min()) for d in ds}
        pr=min(sum(bool(w&q) for q in l) for w in W for l in lines)
        aa=sorted((w for w in W if aper(w)), key=int.bit_count)
        a=min((w.bit_count() for w in aa),default=25)
        b=min(w.bit_count() for w in W)
        inp.append(" ".join(map(str,[m,j,a,b,pr,len(aa),*aa])))
        types.append((m,j))
print("type order:",types,flush=True)
src=r'''
#include <algorithm>
#include <array>
#include <iostream>
#include <set>
#include <vector>
#include <numeric>
#include <map>
#include <cstdint>
using namespace std;
using U=uint32_t;
int pc(U w){return __builtin_popcount(w);}
constexpr U F=(1u<<25)-1;
U low[5];int g5[480][25],im[432][512],nt,ty[9][9],aa[30],raw[30],pr[30],gain[30][30];
U sh(U w,int p){
 int x=p%5,y=p/5*5;U z=((w&low[x])<<x)|((w&(F^low[x]))>>(5-x));
 return ((z<<y)&F)|(z>>(25-y));
}
bool ap(U w){
 if(pc(w)%5)return true;
 for(int p:{1,5,6,7,8,9})if(sh(w,p)==w)return false;
 return true;
}
U norm(U w){U r=w;for(int p=1;p<25;p++)r=min(r,sh(w,p));return r;}
vector<U> rep[30],ori[30];
void makeg(){
 for(int x=0;x<5;x++)for(int p=0;p<25;p++)if(p%5<5-x)low[x]|=1u<<p;
 int g=0;for(int a=0;a<5;a++)for(int b=0;b<5;b++)for(int c=0;c<5;c++)for(int d=0;d<5;d++)if((a*d-b*c)%5){
 for(int s=0;s<25;s++)g5[g][s]=(a*(s%5)+b*(s/5))%5+5*((c*(s%5)+d*(s/5))%5);g++;}
 g=0;for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++)for(int d=0;d<3;d++)
 if((a*d-b*c)%3)for(int u=0;u<3;u++)for(int v=0;v<3;v++){
 for(int w=1;w<512;w++){int s=__builtin_ctz((unsigned)w),x=s%3,y=s/3;
 im[g][w]=im[g][w&(w-1)]|(1<<((a*x+b*y+u)%3+3*((c*x+d*y+v)%3)));}g++;}
}
void pairtable(){
 for(int i=0;i<nt;i++){
  set<U>S;
  for(U w:rep[i])if(pc(w)<=aa[i]+3){
   for(auto &g:g5){U a=0;for(U t=w;t;t&=t-1)a|=1u<<g[__builtin_ctz(t)];S.insert(norm(a));}
  }
  ori[i].assign(S.begin(),S.end());sort(ori[i].begin(),ori[i].end(),[](U a,U b){return pc(a)<pc(b);});
 }
 for(int i=0;i<nt;i++)for(int j=0;j<=i;j++){
  int base=aa[i]+aa[j]-1;
  if(aa[i]<2||aa[j]<2||base>=25)continue;
  int lim=min(25,base+4);
  // Only test hypothetical improvements <4: excluded shapes already have
  // a Kneser lower bound >= base+4 in the aperiodic branch.
  for(U x:rep[i]){
   if(pc(x)+aa[j]-1>=lim)break;
   for(U y:ori[j]){
    if(pc(x)+pc(y)-1>=lim)break;
    U z=0;for(U t=x;t;t&=t-1){z|=sh(y,__builtin_ctz(t));if(pc(z)>=lim)break;}
    if(pc(z)<lim&&ap(z))lim=pc(z);
    if(lim==base)break;
   }
   if(lim==base)break;
  }
  gain[i][j]=gain[j][i]=lim-base;
 }
 for(int i=0;i<nt;i++){
  cout<<"T "<<i<<" "<<aa[i]<<" "<<raw[i]<<" "<<pr[i]<<" ";
  for(int j=0;j<nt;j++)cout<<gain[i][j];cout<<'\n';
 }
}
using A=array<int,9>;
struct P{A j;int base,score,proj;};
int k;A ms{},pos{};
vector<P> universal,anchors;
long long N,forced,anchored,noAnchor,rawleft,rawNO;
map<int,int> residualNA,bymax;map<A,int> nasizes;
void gen(int i,int rem,int base,int proj,int old,A&j,A&t){
 if(i==k){
  if(rem)return;
  int sc=base;
  if(sc<24){
   // Greedy disjoint gains suffice for a lower bound. Try largest gains first.
   int used=0;for(int g=4;g>=1&&sc<24;g--)for(int a=0;a<k;a++)if(!(used>>a&1))
    for(int b=a+1;b<k;b++)if(!(used>>b&1)&&gain[t[a]][t[b]]==g){
     sc+=g;used|=(1<<a)|(1<<b);break;
    }
  }
  if(sc>=24){
   P p{j,old,sc,proj};
   (proj>=4?universal:anchors).push_back(p);
  }
  return;
 }
 int tail=0;for(int r=i+1;r<k;r++)tail+=ms[r];
 for(int u=max(0,rem-tail);u<=min(rem,ms[i]);u++){
  j[i]=u;t[i]=ty[ms[i]][u];int z=t[i];
  gen(i+1,rem-u,base+aa[z]-1,proj+pr[z]-1,old+raw[z]-1,j,t);
 }
}
struct Code{array<unsigned char,9> v;};
vector<Code> Uset,Aset,oldU,oldA;
void codes(const vector<P>&L,vector<Code>&C,bool old){
 set<int>S;C.clear();
 for(auto&p:L){
  if(old&&p.base<24)continue;
  int h=0;for(int i=k-1;i>=0;i--)h=h*3+p.j[i]%3;
  if(!S.insert(h).second)continue;
  Code c{};for(int i=0;i<k;i++){c.v[i]=h%3;h/=3;}C.push_back(c);
 }
}
bool has(const vector<Code>&L){
 for(auto &c:L){
  int x=0,y=0;for(int i=0;i<k;i++){x+=c.v[i]*(pos[i]%3);y+=c.v[i]*(pos[i]/3);}
  if(!(x%3)&&!(y%3))return true;
 }return false;
}
void place(int i,int used,const vector<int>&H){
 if(i==k){
  N++;bool ou=has(oldU);
  if(!ou){rawleft++;if(!has(oldA))rawNO++;}
  if(has(Uset)){forced++;return;}
  bymax[ms[0]]++;
  if(has(Aset)){anchored++;return;}
  noAnchor++;residualNA[ms[0]]++;nasizes[ms]++;return;
 }
 int z=i+1;while(z<k&&ms[z]==ms[i])z++;
 int avail=511^used;
 for(int u=avail;u;u=(u-1)&avail){
  if(pc(u)!=z-i)continue;
  bool keep=true;for(int h:H)if(im[h][u]<u){keep=false;break;}if(!keep)continue;
  int p=i;for(int a=0;a<9;a++)if(u>>a&1)pos[p++]=a;
  vector<int>sub;for(int h:H)if(im[h][u]==u)sub.push_back(h);place(z,used|u,sub);
 }
}
void sizes(int i,int rem,int upper,const vector<int>&G){
 if(i==k){
  if(rem)return;
  A j{},t{};universal.clear();anchors.clear();gen(0,15,0,0,0,j,t);
  codes(universal,Uset,false);codes(anchors,Aset,false);codes(universal,oldU,true);codes(anchors,oldA,true);
  place(0,0,G);return;
 }
 for(int m=(rem+k-i-1)/(k-i);m<=min(upper,rem-(k-i-1));m++){
  ms[i]=m;sizes(i+1,rem-m,m,G);
 }
}
int main(){
 makeg();int m,j,a,b,p,n;while(cin>>m>>j>>a>>b>>p>>n){
  int t=nt++;ty[m][j]=ty[m][m-j]=t;aa[t]=a;raw[t]=b;pr[t]=p;
  while(n--){U w;cin>>w;rep[t].push_back(w);}
 }
 pairtable();cout.flush();
 vector<int>G(432);iota(G.begin(),G.end(),0);
 for(k=7;k<=9;k++){
  N=forced=anchored=noAnchor=rawleft=rawNO=0;bymax.clear();residualNA.clear();nasizes.clear();
  sizes(0,29,8,G);
  cout<<"k="<<k<<" profiles(max<=8)="<<N<<" old remaining/no-anchor "<<rawleft<<"/"<<rawNO
  <<" enhanced forced/anchored/no-anchor "<<forced<<"/"<<anchored<<"/"<<noAnchor<<"\nremaining by max:";
  for(auto e:bymax)cout<<" "<<e.first<<":"<<e.second;
  cout<<"\nno-anchor by max:";for(auto e:residualNA)cout<<" "<<e.first<<":"<<e.second;
  cout<<"\nno-anchor size multisets="<<nasizes.size();
  int ct=0;for(auto&e:nasizes)if(ct++<18){
   cout<<" (";for(int i=0;i<k;i++)cout<<e.first[i];cout<<"):"<<e.second;
  }
  cout<<endl;
 }
}
'''
with tempfile.TemporaryDirectory() as td:
    s=Path(td)/"test.cpp";s.write_text(src);exe=str(s.with_suffix(""))
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",str(s),"-o",exe],check=True)
    subprocess.run([exe],input="\n".join(inp),text=True,timeout=265,check=True)
```
