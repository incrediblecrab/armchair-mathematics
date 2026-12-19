```python
from pathlib import Path
from itertools import combinations
from collections import Counter
import os, shutil, struct, subprocess, time

root = Path("/tmp/packing31_po18h8nb")
assert (root / "packing.py").is_file()
cc = shutil.which("g++") or shutil.which("clang++")
assert cc, "native compiler unavailable"
src = r'''
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using U=uint32_t; using L=uint64_t;
constexpr U G=(1u<<31)-1;
U rot(U m,int t){return ((m<<t)&G)|(m>>(31-t));}
int pc(U m){return __builtin_popcount(m);}
int ix(U b){return __builtin_ctz(b);}
U mix(U x){x^=x>>16; x*=0x7feb352dU; x^=x>>15; x*=0x846ca68bU; return x^(x>>16);}
struct Row{U m,w;};
struct States{
 std::vector<Row> a;
 std::vector<U> tab=std::vector<U>(1024,0);
 void rehash(){
  tab.assign(tab.size()*2,0);
  for(U i=0;i<a.size();++i){
   U j=mix(a[i].m)&(tab.size()-1);
   while(tab[j])j=(j+1)&(tab.size()-1);
   tab[j]=i+1;
  }
 }
 void add(U m,U w){
  U j=mix(m)&(tab.size()-1);
  while(tab[j]){
   Row &r=a[tab[j]-1];
   if(r.m==m){r.w+=w;return;}
   j=(j+1)&(tab.size()-1);
  }
  tab[j]=a.size()+1; a.push_back({m,w});
  if(a.size()*10>tab.size()*7)rehash();
 }
};
U adj[31],cache[32768];
U findpack(U c,int k){
 if(!k)return 0;
 while(pc(c)>=k){
  U b=c&-c; c^=b;
  U s=findpack(c&adj[ix(b)],k-1);
  if(s!=~0u)return s|b;
 }
 return ~0u;
}
U packing(U m){
 U f=0;
 for(U z=m;z;z&=z-1)f|=rot(m,(31-ix(z))%31);
 U &v=cache[(f>>1)&32767];
 if(v)return v;
 U c=G^f;
 for(int i=0;i<31;++i)adj[i]=rot(c,i);
 for(int k=std::min({pc(c),31/pc(m)-1,6});k>=0;--k){
  U s=findpack(c,k);
  if(s!=~0u){v=s|1;return v;}
 }
 std::abort();
}
int main(int argc,char**argv){
 if(argc!=3)return 1;
 U D=strtoul(argv[1],nullptr,10),R=0;
 for(U z=D;z;z&=z-1) R|=1u<<((31-ix(z))%31);
 States F;F.add(G,1);std::vector<U> old;
 for(U z=D;z;z&=z-1){
  U W=rot(R,ix(z));size_t n=F.a.size();old.resize(n);
  for(size_t i=0;i<n;++i)old[i]=F.a[i].w;
  for(size_t i=0;i<n;++i){
   U q=F.a[i].m&W;
   if(pc(q)>=4)F.add(q,old[i]);
  }
  if(F.a.size()>6500000){printf("CAP %zu\n",F.a.size());return 0;}
 }
 FILE *out=fopen(argv[2],"wb");if(!out)return 2;
 L raw=0,cost=0,inc1=0,inc2=0,norb=0,hist[32]={};
 for(Row r:F.a){
  U m=r.m,w=r.w;inc1+=w;
  bool rep=true;
  for(U z=m&~1u;z;z&=z-1)if(rot(m,31-ix(z))<m){rep=false;break;}
  if(!rep)continue;
  U s=packing(m),k=pc(s),used=0;
  for(U z=s;z;z&=z-1){
   U q=rot(m,ix(z));if(q&used)return 3;used|=q;
  }
  L demand=L(w)*(m==G?1:31);
  inc2+=L(w)*(m==G?1:pc(m));raw+=demand;
  cost+=demand*(420/k);hist[pc(m)]+=demand;++norb;
  U record[3]={m,w,s};
  if(fwrite(record,sizeof(U),3,out)!=3)return 4;
 }
 if(fclose(out)||inc1!=inc2)return 5;
 printf("OK %zu %llu %llu %llu",F.a.size(),(unsigned long long)norb,
        (unsigned long long)raw,(unsigned long long)cost);
 for(int i=4;i<=31;++i)printf(" %llu",(unsigned long long)hist[i]);
 puts("");
}
'''
(root / "cover31.cpp").write_text(src)
exe = root / "cover31"
subprocess.run([cc,"-std=c++17","-O3","-mpopcnt",str(root/"cover31.cpp"),"-o",str(exe)],
               check=True)
driver = r'''
from pathlib import Path
from itertools import combinations
from fractions import Fraction
import subprocess, time
root=Path(__file__).resolve().parent
G=(1<<31)-1
def representatives(b):
    ans=set()
    for E in combinations(range(2,31),b-2):
        B=(0,1)+E
        M=sum(1<<x for x in B)
        if M in ans: continue
        def normalized():
            for a in B:
                for c in B:
                    if a!=c:
                        inv=pow((c-a)%31,-1,31)
                        yield sum(1<<((x-a)*inv%31) for x in B)
        ans.add(min(normalized()))
    return sorted(ans)
def run(b, stop):
    reps=representatives(b)
    directory=root/f"b{b}"
    directory.mkdir(exist_ok=True)
    records={}
    capped=[]
    for B in reps:
        if time.monotonic()>=stop:break
        info=directory/f"{B}.txt"
        if not info.exists():
            f=directory/f"{B}.u32"
            line=subprocess.check_output([str(root/"cover31"),str(G^B),str(f)],text=True)
            info.write_text(line)
        s=info.read_text().split()
        if s[0]=="CAP":
            capped.append(B)
        else:
            assert s[0]=="OK"
            records[B]=tuple(map(int,s[1:]))
    target=1<<(31-b)
    stats=(sum(a[2]<=target for a in records.values()),
           sum(a[2]>target and a[3]<=420*target for a in records.values()),
           sum(a[3]>420*target for a in records.values()))
    print("b",b,"affine classes",len(reps),"processed",len(records)+len(capped),
          "singleton/homogeneous-only/unresolved",stats,"caps",capped[:20],flush=True)
    if records:
        worst=sorted(records,key=lambda B:-records[B][3])[:5]
        for B in worst:
            a=records[B]
            print(" B",B,"D",G^B,"states/orbits/raw",a[:3],"cover",
                  str(Fraction(a[3],420)),"target",target,flush=True)
    return len(records)+len(capped)==len(reps)
'''
(root/"sweep.py").write_text(driver)
import runpy
tools=runpy.run_path(str(root/"sweep.py"))
stop=time.monotonic()+225
for b in (4,5,6):
    if time.monotonic()>=stop or not tools["run"](b,stop):break
```
