```python
from pathlib import Path
import tempfile, subprocess, shutil, os
d = Path(tempfile.mkdtemp(prefix="hl_gap_"))
print("workspace", d, "compiler", shutil.which("g++"), flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using K=uint64_t;
using Pol=array<int64_t,37>;
using Tab=unordered_map<K,Pol>;
map<string,Tab> cache;
int masks[9][256],sizes[9];
K pack(const int*a,int m){K v=0; for(int i=0;i<m;i++)v=(v<<5)|a[i];return v;}
void unpack(K v,int*a,int m){for(int i=m-1;i>=0;i--){a[i]=v&31;v>>=5;}}
Tab& schur(const string &w){
 auto it=cache.find(w);if(it!=cache.end())return it->second;
 Tab &out=cache[w];
 if(w.empty()){out[0][0]=1;return out;}
 int m=w.size()+1,l=0;for(char c:w)l+=c-'0';
 const Tab &tail=schur(w.substr(1));
 for(auto &kv:tail){
  int a[9];unpack(kv.first,a,m-1);
  int invalid=0;for(int j=1;j<m-1;j++)if(a[j]==a[j-1])invalid|=1<<j;
  for(int mask=0;mask<1<<(m-1);mask++){
   if((mask&~(mask<<1))&invalid)continue;
   int q=__builtin_popcount((unsigned)mask),h=l-q+m-1,sign=1,i=0;
   int b[9];bool tie=false;
   for(int j=0;j<m-1;j++){
    int u=a[j]+((mask>>j)&1)+m-2-j;
    if(u==h){tie=true;break;}
    if(u<h && i==j)b[i++]=h;
    if(u>h)sign=-sign;
    b[i++]=u;
   }
   if(tie)continue;
   if(i<m)b[i++]=h;
   for(int j=0;j<m;j++)b[j]-=m-1-j;
   auto &p=out[pack(b,m)];int td=(m-1)*(m-2)/2;
   for(int j=0;j<=td;j++)p[q+j]+=sign*kv.second[j];
  }
 }
 for(auto it=out.begin();it!=out.end();){if(it->second==Pol{})it=out.erase(it);else ++it;}
 return out;
}
int main(){
 vector<string> words;
 for(int mask=0;mask<128;mask++){
  string w;for(int j=0;j<7;j++)w+=char('2'+((mask>>j)&1));words.push_back(w);
 }
 words.push_back(string(8,'2'));for(int j=0;j<8;j++)for(char c='3';c<='4';c++){string w(8,'2');w[j]=c;words.push_back(w);}
 ofstream summary("summary.txt");
 for(auto &w:words){
  auto &T=schur(w); int m=w.size()+1,D=m*(m-1)/2;
  int neg=0,negdeg=0,minv=0;int64_t degmask=0;
  for(auto &kv:T)for(int j=0;j<=D;j++)if(kv.second[j]<0){
   neg++;minv=min(minv,(int)kv.second[j]);degmask|=int64_t(1)<<j;
  }
  negdeg=__builtin_popcountll(degmask);
  summary<<w<<" "<<T.size()<<" "<<neg<<" "<<negdeg<<" "<<minv<<" "<<degmask<<"\n";
  if(neg){
   ofstream f(w+".bin",ios::binary);
   for(auto &kv:T){
    f.write((char*)&kv.first,8);
    for(int j=0;j<=D;j++)if(degmask>>j&1)f.write((char*)&kv.second[j],8);
   }
  }
  if(m==9 || w.find('3')!=string::npos)cache.erase(w);
 }
}
'''
(d/"s.cpp").write_text(src)
subprocess.run(["g++","-O3","-std=c++17","s.cpp","-o","schur"],cwd=d,check=True)
subprocess.run([str(d/"schur")],cwd=d,check=True,timeout=270)
rows=[r.split() for r in (d/"summary.txt").read_text().splitlines()]
for n in (8,9):
    rs=[(w,*map(int,v)) for w,*v in rows if len(w)==n-1]
    print(n, "words",len(rs),"with negatives",sum(r[2]>0 for r in rs),
          "negative entries",sum(r[2] for r in rs),"degrees",sum(r[3] for r in rs),
          "min",min(r[4] for r in rs),"max shapes",max(r[1] for r in rs))
    print("sample rows (word, shapes, negative entries, affected degrees, min, degree mask):",
          rs[:4] if n==8 else rs)
print("file MiB",sum(f.stat().st_size for f in d.glob("*.bin"))//2**20)
```
