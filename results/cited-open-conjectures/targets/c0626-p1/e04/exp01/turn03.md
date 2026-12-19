```python
import os, shutil, subprocess, tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="ternary14_"))
print("work directory:", work, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using A=array<int,7>;
using H=uint64_t;
constexpr int N=2187;
int pw[8]={1,3,9,27,81,243,729,2187},dig[N][7],negv[N],ones[N],twos[N];
short ad[N][N];
unsigned char dt[N][N];
H salt[15][15][3];
H mix(H a){a+=0x9e3779b97f4a7c15ULL;a=(a^(a>>30))*0xbf58476d1ce4e5b9ULL;
 a=(a^(a>>27))*0x94d049bb133111ebULL;return a^(a>>31);}
struct Node{
 A M{}; vector<int> tags;
 array<int,14> col{}; array<H,14> color{}; H key=0;
};
void init(){
 for(int i=0;i<N;i++)for(int j=0;j<7;j++){
  int x=dig[i][j]=(i/pw[j])%3;
  ones[i]+=(x==1);twos[i]+=(x==2);negv[i]+=((3-x)%3)*pw[j];}
 for(int i=0;i<N;i++)for(int j=0;j<N;j++){
  ad[i][j]=3*ad[i/3][j/3]+(i%3+j%3)%3;
  dt[i][j]=(dt[i/3][j/3]+(i%3)*(j%3))%3;}
 for(int a=0;a<15;a++)for(int b=0;b<15;b++)for(int s=0;s<3;s++)
  salt[a][b][s]=mix((15*a+b)*3+s);
}
void words(const A&m,int d,int *w){
 w[0]=0;
 for(int j=0;j<d;j++)for(int q=0;q<pw[j];q++){
  w[q+pw[j]]=ad[w[q]][m[j]];w[q+2*pw[j]]=ad[w[q]][negv[m[j]]];}
}
void describe(Node &p,int d){
 int l=7+d,w[N];words(p.M,d,w);
 for(int j=0;j<7;j++)for(int i=0;i<d;i++)p.col[j]+=pw[i]*dig[p.M[i]][j];
 for(int i=0;i<d;i++)p.col[7+i]=pw[i];
 H glob=0;
 for(int q=0;q<pw[d];q++){
  int a=ones[w[q]]+ones[q],b=twos[w[q]]+twos[q];
  glob+=mix(15*a+b);
  for(int j=0;j<l;j++)p.color[j]+=salt[a][b][dt[q][p.col[j]]];
 }
 p.key=mix(glob);for(int j=0;j<l;j++)p.key+=mix(p.color[j]);
}
// Linear-code equivalence under index permutations: an invertible linear
// map must carry the multiset of generator columns to the other multiset.
bool same(const Node&p,const Node&r,int d){
 int l=7+d,m1[N]={},m2[N]={},s1[N]={},s2[N]={},bas[7],ord[14],freq[14]={};
 for(int j=0;j<l;j++){m1[p.col[j]]++;m2[r.col[j]]++;ord[j]=j;
  for(int k=0;k<l;k++)freq[j]+=p.color[j]==p.color[k];}
 if(m1[0]!=m2[0])return false;
 sort(ord,ord+l,[&](int a,int b){return freq[a]<freq[b];});
 int h=0;
 for(int i=0;i<l && h<d;i++){
  int j=ord[i],v=p.col[j],n=pw[h];
  if(find(s1,s1+n,v)!=s1+n)continue;
  bas[h++]=j;
  for(int k=0;k<n;k++){s1[k+n]=ad[s1[k]][v];s1[k+2*n]=ad[s1[k]][negv[v]];}
 }
 if(h!=d)abort();
 auto rec=[&](auto&&self,int s)->bool{
  if(s==d)return true;
  int i=bas[s],n=pw[s];
  for(int j=0;j<l;j++){
   int v=r.col[j];
   if(r.color[j]!=p.color[i] || m2[v]!=m1[p.col[i]] ||
      find(r.col.begin(),r.col.begin()+j,v)!=r.col.begin()+j ||
      find(s2,s2+n,v)!=s2+n)continue;
   bool ok=true;
   for(int k=0;k<n && ok;k++){
    int u=s2[k+n]=ad[s2[k]][v],z=s2[k+2*n]=ad[s2[k]][negv[v]];
    ok=m1[s1[k+n]]==m2[u] && m1[s1[k+2*n]]==m2[z];}
   if(ok && self(self,s+1))return true;
  }
  return false;
 };
 return rec(rec,0);
}
int main(int argc,char**argv){
 init();int start=argc>1?atoi(argv[1]):0, end=argc>2?atoi(argv[2]):7;
 vector<Node> cur;
 if(!start){Node b;b.tags={0};cur.push_back(b);}
 else{
  ifstream f("level"+to_string(start)); int num;
  if(!(f>>num))return 2;
  for(int h=0;h<num;h++){Node p;for(int j=0;j<start;j++)f>>p.M[j];
   int n;f>>n;p.tags.resize(n);for(int&v:p.tags)f>>v;
   if(!f)return 3;cur.push_back(move(p));}
 }
 for(int d=start;d<end;d++){
  vector<Node> nx;unordered_map<H,vector<int>> bins;
  long long tried=0,pass=0,balanced_dead=0;
  for(const Node&p:cur){
   int w[N],prev[7],col[7]={};words(p.M,d,w);
   for(int j=0;j<7;j++){
    for(int k=0;k<d;k++)col[j]+=dig[p.M[k]][j]*pw[k];
    prev[j]=-1;for(int k=0;k<j;k++)if(col[k]==col[j])prev[j]=k;
   }
   for(int v=0;v<N;v++){
    if((ones[v]+2*twos[v])%3!=2)continue;
    bool ok=true;
    for(int j=0;j<7;j++)if(prev[j]>=0 && dig[v][prev[j]]>dig[v][j])ok=false;
    if(!ok)continue;
    tried++;int cond[N],ncond=0;
    for(int q=0;q<pw[d];q++){
     int b0=ad[w[q]][v],a=1+ones[b0]+ones[q],b=twos[b0]+twos[q];
     bool bal=a==b,obs=(a+2*b==15 || 2*a+b==15);
     if(bal && obs){ok=false;break;}
     if(bal || obs)cond[ncond++]=bal?q+1:-(q+1);
    }
    if(!ok){balanced_dead++;continue;}
    Node child;child.M=p.M;child.M[d]=v;
    for(int g:p.tags){
     int mask=7;
     for(int i=0;i<ncond && mask;i++){
      int c=cond[i],t=(3-dt[g][abs(c)-1])%3,bit=1<<t;
      mask &= c>0?bit:7^bit;
     }
     for(int z=0;z<3;z++)if(mask&(1<<z))child.tags.push_back(g+pw[d]*z);
    }
    if(child.tags.empty())continue;
    pass++;
    describe(child,d+1);auto &bucket=bins[child.key];
    bool duplicate=false;for(int i:bucket)if(same(child,nx[i],d+1)){duplicate=true;break;}
    if(!duplicate){bucket.push_back(nx.size());nx.push_back(move(child));}
   }
  }
  int j=d+1;ofstream out("level"+to_string(j));out<<nx.size()<<"\n";
  long long tagcount=0,aff=0,nonaff=0;
  for(const auto&p:nx){
   for(int k=0;k<j;k++)out<<p.M[k]<<' ';
   out<<p.tags.size();for(int g:p.tags){out<<' '<<g;aff+=g==0;nonaff+=g!=0;}
   out<<"\n";tagcount+=p.tags.size();
  }out.close();
  cout<<"points "<<7+j<<" tried "<<tried<<" (5,5)-dead "<<balanced_dead
      <<" viable before iso "<<pass<<" projection classes "<<nx.size()
      <<" affine tags "<<aff<<" nonaffine tags "<<nonaff<<endl;
  cur=move(nx);if(cur.empty())break;
 }
}
'''
(work/"search.cpp").write_text(src)
cc = shutil.which("g++") or shutil.which("clang++")
if cc:
    subprocess.run([cc,"-std=c++17","-O3","search.cpp","-o","search"],cwd=work,check=True)
    try:
        subprocess.run(["./search","0","7"],cwd=work,check=True,timeout=265)
    except subprocess.TimeoutExpired:
        print("Saved completed levels:", sorted(p.name for p in work.glob("level*")))
else:
    print("No C++ compiler; use a Python implementation.")
```
