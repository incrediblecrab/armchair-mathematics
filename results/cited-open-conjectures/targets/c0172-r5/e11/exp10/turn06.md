```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <random>
#include <set>
#include <vector>
using namespace std;
using Tri=array<int,3>;
using Clock=chrono::steady_clock;
mt19937 gen(141405);
int rnd(int n){return uniform_int_distribution<int>(0,n-1)(gen);}
int pc(int x){return __builtin_popcount((unsigned)x);}
int rim[]={0,1,2,3,4,10,9,8,7,6,5,11,12};
int T[10],bad[16],allow[64],cat[13]={1},hole[16];
bool seam(int i,int j){return j==i+1 && i!=4;}
struct Row{unsigned p,q;int center,a;};
struct Disk{
 vector<Tri> F,M; vector<int> ns[14];
 bool E[14][14]={},prot[14]={},neq[14][14]={};
 int pm[256][14]={},cm[256][4]={};bool viable[256]={};
 void face(int x,int y,int z){Tri f{x,y,z};sort(f.begin(),f.end());F.push_back(f);}
 void poly(vector<int> g){
   int n=g.size();if(n<3)return;
   int t=rnd(cat[n-2]),k=1;
   while(t>=cat[k-1]*cat[n-k-2]){t-=cat[k-1]*cat[n-k-2];k++;}
   face(g[0],g[k],g[n-1]);
   poly(vector<int>(g.begin(),g.begin()+k+1));poly(vector<int>(g.begin()+k,g.end()));
 }
 void build(int s,int mode){
   int d=3+rnd(11);vector<int>S; vector<int> inds(13);
   for(int i=0;i<13;i++)inds[i]=i;
   do{shuffle(inds.begin(),inds.end(),gen);S.assign(inds.begin(),inds.begin()+d);sort(S.begin(),S.end());}
   while(none_of(S.begin(),S.end(),[](int j){return rim[j]==1||rim[j]==2;})||
         none_of(S.begin(),S.end(),[](int j){return rim[j]==6||rim[j]==7;}));
   for(int i=0;i<d;i++){
     vector<int>g;int a=S[i],b=S[(i+1)%d]+(i+1==d?13:0);
     for(int j=a;j<=b;j++)g.push_back(rim[j%13]);
     face(13,g[0],g.back());poly(g);
   }
   sort(F.begin(),F.end());
   for(auto f:F){
     bool mark=mode==0 || rnd(4)<mode;
     for(int v:f)if(v==1||v==2||v==6||v==7||(!s&&(v==11||v==12)))mark=false;
     if(mark){M.push_back(f);for(int v:f)prot[v]=true;}
     for(int v:f)for(int w:f)if(v!=w){E[v][w]=true;if(mark)neq[v][w]=true;}
   }
   for(int v=0;v<14;v++)for(int w=0;w<14;w++)if(E[v][w])ns[v].push_back(w);
   for(int z=0;z<256;z++){
     viable[z]=true;
     for(int j=0;j<4;j++)cm[z][j]=1<<((z>>(2*j))&3);
     for(int j=10;j<14;j++)for(int k=j+1;k<14;k++)
       if(neq[j][k] && cm[z][j-10]==cm[z][k-10])viable[z]=false;
     for(int v=0;v<14;v++)for(int w:ns[v])if(w>=10)pm[z][v]|=cm[z][w-10];
   }
 }
 vector<Row> rows(){
   int base[14]={},ban[4]={};
   for(int v=0;v<14;v++)for(int w:ns[v])if(w<10){
     base[v]|=1<<T[w];
     if(neq[v][w]){
       if(v<10 && T[v]==T[w])return {};
       if(v>=10)ban[v-10]|=1<<T[w];
     }
   }
   vector<Row>out;
   for(int z=0;z<256;z++){
     if(!viable[z])continue;
     bool ok=true;
     for(int i=0;i<4;i++)if(ban[i]&cm[z][i])ok=false;
     for(int i=11;i<14;i++)if(!prot[i] && pc(base[i]|pm[z][i])<min(3,(int)ns[i].size()))ok=false;
     if(!ok)continue;
     int a=base[10]|pm[z][10],k=pc(a),cc=prot[10]||k>=3?15:k==2?(15^a):0;
     if(!cc)continue;
     Row r{0,0,cc,cm[z][0]};
     for(int i=0;i<10;i++)if(!prot[i]){
       unsigned t=bad[base[i]|pm[z][i]];
       if(i<5)r.p|=t<<(6*i);else r.q|=t<<(6*(i-5));
     }
     out.push_back(r);
   }
   sort(out.begin(),out.end(),[](auto x,auto y){return array<unsigned,4>{x.p,x.q,(unsigned)x.center,(unsigned)x.a}<array<unsigned,4>{y.p,y.q,(unsigned)y.center,(unsigned)y.a};});
   out.erase(unique(out.begin(),out.end(),[](auto x,auto y){return x.p==y.p&&x.q==y.q&&x.center==y.center&&x.a==y.a;}),out.end());
   return out;
 }
 void print(){
   for(auto f:F)printf("(%d,%d,%d),",f[0],f[1],f[2]);puts("");
   printf("marks: ");for(auto f:M)printf("(%d,%d,%d),",f[0],f[1],f[2]);puts("");
 }
};
int joint(Disk& a,Disk& b){
 auto x=a.rows();if(x.empty())return 0;
 auto y=b.rows();if(y.empty())return 0;
 int sig=0, pq=(1<<T[4])|(1<<T[9]);
 for(auto r:x)for(auto s:y){
   int cc=r.center&s.center;if(!cc)continue;
   unsigned p=r.p&s.p,q=r.q&s.q;
   int pp=(p&0xffffff)?0:allow[p>>24],qq=(q&0xffffff)?0:allow[q>>24];
   bool h=pc(pq|r.a|s.a)>=3;
   // Bit i means there is an aligned pair of complete side rows
   // satisfying all tests in i (1=P, 2=Q, 4=center).
   int f=1;
   if(cc&pp)f|=2;
   if(cc&qq)f|=4;
   if(cc&pp&qq)f|=8;
   if(h)f|=f<<4;
   sig|=f;
   if(sig&128)return 255;
 }
 return sig;
}
int main(){
 for(int n=1;n<13;n++)for(int k=0;k<n;k++)cat[n]+=cat[k]*cat[n-1-k];
 int j=0;for(int a=0;a<4;a++)for(int b=a+1;b<4;b++,j++){
   int m=(1<<a)|(1<<b);
   for(int w=0;w<16;w++)if(!(w&~m))bad[w]|=1<<j;
   for(int s=0;s<64;s++)if((s>>j)&1)allow[s]|=m;
 }
 for(auto& k:allow)k^=15;
 auto start=Clock::now();
 int count[4]={}, hist[256]={},ng=0,tests=0;bool complete=false;
 while(ng<12000 && chrono::duration<double>(Clock::now()-start).count()<267){
   Disk a,b;int mode=rnd(4);a.build(0,mode);b.build(1,mode);
   bool legal=true;
   for(int i=0;i<10;i++)for(int j=i+1;j<10;j++)
       if(!seam(i,j)&&a.E[i][j]&&b.E[i][j])legal=false;
   if(!legal)continue;
   // In a simple join all ten seam vertices have degree at least three.
   for(int i=0;i<10;i++)assert((int)(a.ns[i].size()+b.ns[i].size())-
          (i%5==0||i%5==4?1:2)+(i%5==4)>=3);
   ng++;set<int>seen;
   for(int trial=0;trial<384;trial++){
     int code=0,r=trial%3;
     for(int i=0;i<10;i++)T[i]=rnd(4);
     if(r==1)T[9]=T[4];
     if(r==2){T[1]=T[3];T[6]=T[8];}
     int perm[4]={-1,-1,-1,-1},next=0;
     for(auto& t:T){if(perm[t]<0)perm[t]=next++;t=perm[t];code=4*code+t;}
     if(!seen.insert(code).second)continue;
     int s=joint(a,b);tests++;hist[s]++;
     bool c[4]={(s&6)==6 && !(s&8),
                (s&24)==24 && !(s&128),
                (s&104)==104 && !(s&128),
                (s&96)==96 && !(s&8)};
     for(int k=0;k<4;k++)if(c[k] && count[k]++==0){
       printf("type %d graph %d canonical fixed trace ",k,ng);
       for(int t:T)printf("%d",t);printf(" allowing-subsets bitset %d\n",s);
       a.print();b.print();fflush(stdout);
     }
   }
   if(count[2]&&count[3]&&ng>=500){complete=true;break;}
 }
 printf("ordered sampled graph-mark pairs %d distinct canonical trace tests within pairs %d\n",ng,tests);
 printf("types: P,Q separate only; PQ and H separate only; every pair but not all three; PH and QH but not PQ: ");
 for(int k:count)printf("%d ",k);puts("");
 printf("signature histogram: ");for(int k=0;k<256;k++)if(hist[k])printf("%d:%d ",k,hist[k]);puts("");
}
'''
with TemporaryDirectory() as td:
    p=Path(td)
    (p/"join.cc").write_text(src)
    subprocess.run([shutil.which("c++") or "g++","-O3","-std=c++17",str(p/"join.cc"),"-o",str(p/"join")],check=True)
    subprocess.run([str(p/"join")],check=True)
```

