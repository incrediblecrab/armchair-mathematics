```python
from pathlib import Path
from tempfile import mkdtemp
from hashlib import sha256
import json, shutil, subprocess, time, zlib

# Complete the proof audit for the large marked classes. A certificate is a
# closed set of nonterminal sweep states. The verifier reads it back and
# enumerates moves from right to left, independently of the left-to-right
# generator. It must not find an accepting state or an escaping edge.
root = Path(mkdtemp(prefix="sweep_cuts_", dir=".")).resolve()
src = r'''
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
using W=array<int,12>;
using Clock=chrono::steady_clock;
int a,b,m,n,all,R,B;
unordered_set<U> cut;
uint64_t checkedEdges;
bool aborted;
Clock::time_point deadline;

U key(const W&w,int h,int bad){
 U u=0;for(int i=0;i<n;i++)u=(u<<4)|w[i];
 return ((u<<n)|bad)<<3|h;
}
void decode(U u,W&w,int&h,int&bad){
 h=u&7;u>>=3;bad=u&all;u>>=n;
 for(int i=n-1;i>=0;i--){w[i]=u&15;u>>=4;}
 if(u)abort();
}

// Every remaining G direction consumes one mixed pair at each finite red
// and at least one distinct blue-blue pair. Away from G, a red-red switch
// always needs a common blue, and a blue-blue switch needs a common red.
// A same-color pair separated initially by another color is not p-parallel.
enum { DEAD, OPEN, ACCEPT };
int classify(const W&w,int h,int bad){
 int future[12]{},bb=0,mixed=0,pos[12];
 for(int j=0;j<n;j++)pos[w[j]]=j;
 for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)if(pos[x]<pos[y]){
  bool dx=(R>>x)&1,dy=(R>>y)&1;
  if(dx!=dy){future[x]|=1<<y;future[y]|=1<<x;mixed++;}
  else if(!dx)bb++;
 }
 if(bb<h)return DEAD;
 for(int x=0;x<n;x++){
  int k=popcount((unsigned)future[x]);bool red=(R>>x)&1,unsafe=(bad>>x)&1;
  if(red && k<h+(unsafe?0:2))return DEAD;
  if(!red && !unsafe && k<(h?1:2))return DEAD;
 }
 for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)if(pos[x]<pos[y]){
  bool dx=(R>>x)&1,dy=(R>>y)&1;
  if(dx!=dy||(!dx&&h))continue;
  int interval=((1<<(y+1))-1)^((1<<x)-1);
  bool mandatory=(interval&(dx?B:R))!=0;
  // A p-class also retains its entire initial internal order.
  for(int z=x;!mandatory&&z<y;z++)mandatory=pos[z]>pos[z+1];
  if(mandatory && !(future[x]&future[y]))return DEAD;
 }
 if(mixed)return OPEN;
 if(h||bad!=all)return DEAD;
 // The final permutation is the reverse order of the initial p-classes,
 // with the initial order preserved within each monochromatic class.
 int high=n;
 for(int i=0;i<n;){
  int j=i+1;while(j<n&&w[j-1]<w[j])j++;
  if(w[i]!=high-(j-i))return DEAD;
  for(int k=i;k<j;k++)
   if(w[k]!=w[i]+k-i||(((R>>w[k])^(R>>w[i]))&1))return DEAD;
  high=w[i];i=j;
 }
 return ACCEPT;
}

void generate(const W&,int,int);
void leftAnchor(const W&w,W v,int h,int bad,int i,bool gBad){
 if(aborted)return;
 if(i==n){if(gBad)generate(v,h-1,bad);return;}
 int r=0,bl=0;
 for(int j=i;j<n&&(j==i||w[j-1]<w[j]);j++){
  int bit=1<<w[j];if(bit&R)r|=bit;else bl|=bit;
  if(r&&popcount((unsigned)bl)>1)break;
  if(r&&!bl)continue;
  W u=v;reverse(u.begin()+i,u.begin()+j+1);
  leftAnchor(w,u,h,bad|(r?bl:0),j+1,gBad||(!r&&j>i));
 }
}
void generate(const W&w,int h,int bad){
 if(aborted)return;
 int c=classify(w,h,bad);
 if(c==ACCEPT){cerr<<"accepting word; not an exclusion\n";exit(7);}
 if(c==DEAD)return;
 if(!cut.insert(key(w,h,bad)).second)return;
 if((cut.size()&8191)==0 && (Clock::now()>deadline||cut.size()>3200000)){
  aborted=true;return;
 }
 if(h)leftAnchor(w,w,h,bad,0,false);
 for(int i=0;i<n;i++){
  int r=0,bl=0;
  for(int j=i;j<n&&(j==i||w[j-1]<w[j]);j++){
   int bit=1<<w[j];if(bit&R)r|=bit;else bl|=bit;
   int cr=popcount((unsigned)r),cb=popcount((unsigned)bl);
   if(cr>1&&cb>1)break;
   if(!cr||!cb)continue;
   W u=w;reverse(u.begin()+i,u.begin()+j+1);
   generate(u,h,bad|(cr>1?bl:0)|(cb>1?r:0));
  }
 }
}

void edge(const W&w,int h,int bad){
 checkedEdges++;int c=classify(w,h,bad);
 if(c==ACCEPT||(c==OPEN&&!cut.count(key(w,h,bad)))){
  cerr<<"certificate has an escaping edge\n";exit(8);
 }
}
// Independent move enumeration by right endpoints. A block can reverse
// exactly when it is increasing in initial labels. At a g-layer a finite
// red needs exactly one blue; g itself needs a blue-only multiple block.
void rightAnchor(const W&w,W u,int h,int bad,int end,bool witness){
 if(!end){if(witness)edge(u,h-1,bad);return;}
 int blue=0,red=0;
 for(int i=end-1;i>=0;i--){
  if(i+1<end&&w[i]>w[i+1])break;
  if(R&(1<<w[i]))red++;else blue|=1<<w[i];
  int nb=popcount((unsigned)blue);
  if(red&&nb!=1)continue;
  for(int k=i;k<end;k++)u[k]=w[end-1-(k-i)];
  rightAnchor(w,u,h,bad|(red?blue:0),i,witness||(!red&&nb>=2));
 }
}
void verifyState(const W&w,int h,int bad){
 if(classify(w,h,bad)!=OPEN)abort();
 if(h)rightAnchor(w,w,h,bad,n,false);
 for(int end=n;end>=2;end--){
  int mask=1<<w[end-1];
  for(int i=end-2;i>=0&&w[i]<w[i+1];i--){
   mask|=1<<w[i];int nr=popcount((unsigned)(mask&R)),nb=popcount((unsigned)(mask&B));
   if(min(nr,nb)!=1)continue;
   int extra=nr>1?(mask&B):nb>1?(mask&R):0;
   W u=w;for(int j=i;j<end;j++)u[j]=w[end-1-(j-i)];
   edge(u,h,bad|extra);
  }
 }
}
void varint(ostream&f,U x){
 while(x>=128){f.put(char((x&127)|128));x>>=7;}f.put(char(x));
}
U readvar(istream&f){
 U x=0;for(int b=0;b<=63;b+=7){
  int c=f.get();if(c<0)abort();x|=U(c&127)<<b;if(c<128)return x;
 }abort();
}
int main(int argc,char**argv){
 a=atoi(argv[1]);b=atoi(argv[2]);m=atoi(argv[3]);n=a+b-m;all=(1<<n)-1;
 if(n>12||n*4+n+3>64)abort();
 W initial{};for(int i=0;i<n;i++)initial[i]=i;
 auto stop=Clock::now()+chrono::milliseconds(atoi(argv[5]));
 int done=0,unknown=0;U states=0,edges=0,totalBytes=0;
 for(R=0;R<=all;R++){
  if(popcount((unsigned)R)!=a-m)continue;
  int rev=0;for(int i=0;i<n;i++)rev=2*rev+((R>>i)&1);
  if(R>rev)continue;
  B=all^R;cut.clear();aborted=false;checkedEdges=0;
  if(Clock::now()>=stop){unknown++;cout<<"UNKNOWN "<<R<<"\n";continue;}
  deadline=min(stop,Clock::now()+chrono::seconds(12));
  generate(initial,m,0);
  if(aborted){unknown++;cout<<"UNKNOWN "<<R<<"\n";continue;}
  string name=string(argv[4])+"/"+to_string(a)+"_"+to_string(b)+"_"+to_string(m)+"_"+to_string(R)+".cut";
  vector<U> sorted(cut.begin(),cut.end());sort(sorted.begin(),sorted.end());
  {
   ofstream out(name,ios::binary);varint(out,sorted.size());U prev=0;
   for(U x:sorted){varint(out,x-prev);prev=x;}
   if(!out)abort();totalBytes+=out.tellp();
  }
  cut.clear();sorted.clear();
  {
   ifstream in(name,ios::binary);U len=readvar(in),x=0;
   for(U j=0;j<len;j++){x+=readvar(in);if(!cut.insert(x).second)abort();}
   if(in.peek()!=EOF)abort();
  }
  edge(initial,m,0);
  for(U x:cut){W w;int h,bad;decode(x,w,h,bad);verifyState(w,h,bad);}
  done++;states+=cut.size();edges+=checkedEdges;
 }
 cout<<"CHECKED "<<done<<" UNKNOWN "<<unknown<<" STATES "<<states
     <<" ROOTS_AND_EDGES "<<edges<<" BYTES "<<totalBytes<<endl;
}
'''
(root/"closure.cpp").write_text(src)
exe=root/"closure"
subprocess.run([shutil.which("g++") or "clang++","-std=c++20","-O3",
                str(root/"closure.cpp"),"-o",str(exe)],check=True)
manifest=[]
for a,b,m,ms in [(9,8,6,15000),(8,9,6,95000),(9,8,5,95000)]:
    t=time.monotonic()
    proc=subprocess.run([str(exe),str(a),str(b),str(m),str(root),str(ms)],
                        text=True,capture_output=True,check=True)
    print((a,b,m),proc.stdout.strip(),"seconds",round(time.monotonic()-t,2),flush=True)
    count=0
    for f in sorted(root.glob(f"{a}_{b}_{m}_*.cut")):
        raw=f.read_bytes()
        manifest.append((f.name,len(raw),sha256(raw).hexdigest()))
        f.with_suffix(".cut.zlib").write_bytes(zlib.compress(raw,1))
        f.unlink()
        count+=1
    assert f"CHECKED {count} UNKNOWN" in proc.stdout
data=json.dumps(manifest,separators=(",",":")).encode()
(root/"manifest.json").write_bytes(data)
print("Closed-set certificates",len(manifest),"manifest SHA-256",sha256(data).hexdigest(),
      "certificate directory",root)
```
