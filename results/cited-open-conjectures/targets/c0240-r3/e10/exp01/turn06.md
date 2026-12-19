```python
from pathlib import Path
from tempfile import TemporaryDirectory
from fractions import Fraction
from itertools import combinations
from collections import Counter
from math import comb
import hashlib, shutil, subprocess, time

# Compact replay: try to replace the packing search and its 32 million
# stored rows by one deterministic arithmetic-progression rule for every mask.
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using U=uint32_t;using L=uint64_t;
const U G=(1u<<31)-1;
U bit(int i){return 1u<<i;}
int pc(U x){return __builtin_popcount(x);}
int ix(U x){return __builtin_ctz(x);}
U rot(U x,int i){return ((x<<i)&G)|(x>>(31-i));}
bool rep(U x){
 for(U z=x&~1u;z;z&=z-1)if(rot(x,31-ix(z))<x)return false;
 return true;
}
int lengths[32768],steps[32768];
int ap(U m,bool verify=false){
 U f=0;for(U z=m;z;z&=z-1)f|=rot(m,(31-ix(z))%31);
 int id=(f>>1)&32767;
 if(!lengths[id]){
  for(int j=1;j<=15;++j){
   int k=1;while(k<7&&!(f&bit(j*k%31)))++k;
   if(k>lengths[id]){lengths[id]=k;steps[id]=j;}
  }
 }
 if(verify){
  U used=0;
  for(int t=0;t<lengths[id];++t){
   U r=rot(m,t*steps[id]%31);if(used&r)std::abort();used|=r;
  }
 }
 return lengths[id];
}
std::vector<std::array<int,4>> shapes;
U perm[31][4][256];int inv[31];L tail[32];
void init(){
 for(int h=1;h<=4;++h){
  U v=(1u<<(h-1))-1;
  while(v<(1u<<30)){
   U m=(v<<1)|1;
   if(rep(m)){
    std::array<int,4>a={0,0,0,0};int j=0;
    for(U z=m&~1u;z;z&=z-1)a[j++]=ix(z);
    a[3]=h==4?420/std::min(3,ap(m,true)):0;
    shapes.push_back(a);
   }
   if(!v)break;
   U l=v&-v,t=v+l;v=t|(((t^v)>>2)/l);
  }
 }
 if(shapes.size()!=1176)std::abort();
 for(int n=0;n<32;++n){
  L c=1,s=1;for(int j=1;j<=4&&j<=n;++j){c=c*(n-j+1)/j;s+=c;}
  tail[n]=(1ull<<n)-s;
 }
 for(int a=1;a<31;++a){
  for(int c=1;c<31;++c)if(a*c%31==1)inv[c]=a;
  for(int k=0;k<4;++k)for(int v=1;v<256;++v){
   int i=8*k+ix(v);
   perm[a][k][v]=perm[a][k][v&(v-1)]|(i<31?bit(a*i%31):0);
  }
 }
}
U mul(int a,U m){
 return perm[a][0][m&255]|perm[a][1][(m>>8)&255]|
        perm[a][2][(m>>16)&255]|perm[a][3][m>>24];
}
U mix(U x){
 x^=x>>16;x*=0x7feb352du;x^=x>>15;x*=0x846ca68bu;return x^(x>>16);
}
struct DP{
 struct Row{U m,w;};
 std::vector<Row>a;
 std::vector<U>tab=std::vector<U>(1024,0);
 void add(U m,U w){
  U j=mix(m)&(tab.size()-1);
  while(tab[j]){
   Row&r=a[tab[j]-1];if(r.m==m){r.w+=w;return;} j=(j+1)&(tab.size()-1);
  }
  tab[j]=a.size()+1;a.push_back({m,w});
  if(10*a.size()>7*tab.size()){
   tab.assign(2*tab.size(),0);
   for(U i=0;i<a.size();++i){
    j=mix(a[i].m)&(tab.size()-1);
    while(tab[j])j=(j+1)&(tab.size()-1);
    tab[j]=i+1;
   }
  }
 }
};
FILE *records;
struct Stats{
 L n[8]={},dpmax[6]={},rows=0;
 U arg[6]={};
}st[32];
void test(U D){
 int d=pc(D);auto &s=st[d];L lim=420ull<<d;
 U r[31],small[1176];int n=0;
 for(int i=0;i<31;++i)r[i]=rot(D,i);
 L alltail=0,t3=0;
 for(auto p:shapes){
  U c=D&r[p[0]]&r[p[1]]&r[p[2]];
  if(pc(c)<4)continue;
  small[n++]=c;
  if(p[3]){L a=tail[pc(c)];alltail+=a;t3+=a*p[3];}
 }
 if(420*(1+31*(n+alltail))<=lim){++s.n[0];return;}
 L bound=420+31*t3;
 for(int i=0;i<n;++i)bound+=31*(420/std::min(3,ap(small[i])));
 if(bound<=lim){++s.n[1];return;}
 DP f;f.add(G,1);std::vector<U> old;
 U R=0;for(U z=D;z;z&=z-1)R|=bit((31-ix(z))%31);
 for(U z=D;z;z&=z-1){
  U W=rot(R,ix(z));size_t n=f.a.size();old.resize(n);
  for(size_t i=0;i<n;++i)old[i]=f.a[i].w;
  for(size_t i=0;i<n;++i){
   U q=f.a[i].m&W;if(pc(q)>=4)f.add(q,old[i]);
  }
 }
 L hist[8]={},anchored=0,recovered=0;
 for(auto a:f.a){
  anchored+=a.w;if(!rep(a.m))continue;
  int k=ap(a.m,true);
  hist[k]+=L(a.w)*(a.m==G?1:31);
  recovered+=L(a.w)*(a.m==G?1:pc(a.m));
  ++s.rows;
 }
 if(anchored!=recovered)std::abort();
 int category=7;
 for(int cap=2;cap<=7;++cap){
  L c=0;
  for(int k=1;k<=7;++k)c+=hist[k]*(420/std::min(cap,k));
  if(cap==3&&c>bound)std::abort();
  if(c>s.dpmax[cap-2]){s.dpmax[cap-2]=c;s.arg[cap-2]=D;}
  if(c<=lim&&category==7)category=cap-1;
 }
 // categories 2..6 are exact AP covers of length <=3..7; count exact
 // successes at cap 2 with cap 3 to keep the screened cases separate.
 ++s.n[std::max(2,category)];
 U key=D;
 if(fwrite(&key,4,1,records)!=1||fwrite(hist+1,8,7,records)!=7)std::abort();
}
int main(int argc,char**argv){
 if(argc!=3)return 1;
 records=fopen(argv[2],"wb");if(!records)return 2;
 init();int k=std::atoi(argv[1]);
 std::vector<L> seen(1u<<23,0);
 U v=(1u<<(k-2))-1;
 while(v<(1u<<29)){
  U A=(v<<2)|3;
  if(!(seen[v>>6]&(1ull<<(v&63)))){
   U im[31];for(int j=1;j<31;++j)im[j]=mul(j,A);
   for(U z=A;z;z&=z-1){
    int a=ix(z);
    for(U y=A^bit(a);y;y&=y-1){
     int u=inv[(31+ix(y)-a)%31];
     U m=rot(im[u],(31-a*u%31)%31);
     if((m&3)!=3||m<A)std::abort();
     U id=m>>2;seen[id>>6]|=1ull<<(id&63);
    }
   }
   test(A);if(k>=4)test(G^A);
  }
  if(!v)break;
  U l=v&-v,t=v+l;v=t|(((t^v)>>2)/l);
 }
 if(fclose(records))return 3;
 for(int d:{k,31-k}){
  auto &s=st[d];L total=0;for(L n:s.n)total+=n;if(!total)continue;
  printf("%d",d);
  for(L n:s.n)printf(" %llu",(unsigned long long)n);
  printf(" %llu",(unsigned long long)s.rows);
  for(int i=0;i<6;++i)printf(" %llu %u",(unsigned long long)s.dpmax[i],s.arg[i]);
  puts("");
 }
}
'''
def burnside(k):
    s=comb(31,k)
    for a in range(2,31):
        t=next(i for i in range(1,31) if pow(a,i,31)==1)
        s+=31*sum(comb(30//t,(k-e)//t) for e in (0,1) if not (k-e)%t)
    return s//930

import struct
start=time.monotonic()
with TemporaryDirectory(prefix="ap31_") as tmp:
    root=Path(tmp)
    (root/"a.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","-march=native",
                    str(root/"a.cpp"),"-o",str(root/"a")],check=True)
    total=[0]*8
    dig=hashlib.sha256()
    maxratio=[(Fraction(0),0,()) for _ in range(6)]
    for k in range(2,16):
        block=root/"hist.bin"
        lines=subprocess.check_output([str(root/"a"),str(k),str(block)],text=True,
                                      timeout=max(1,250-(time.monotonic()-start))).splitlines()
        data=block.read_bytes()
        dig.update(data)
        hists={D:h for D,*h in struct.iter_unpack("=I7Q",data)}
        nr=0
        for line in lines:
            d,*v=map(int,line.split())
            counts=v[:8]
            assert sum(counts)==burnside(k)
            nr+=sum(counts[2:])
            total=[a+b for a,b in zip(total,counts)]
            for j,(num,D) in enumerate(zip(v[9::2],v[10::2])):
                if not D:continue
                h=hists[D]
                c=sum(Fraction(w,min(j+2,i)) for i,w in enumerate(h,1))
                assert 420*c==num
                maxratio[j]=max(maxratio[j],(c/(1<<d),D,h))
            print("d",d,"singleton,AP3 screen, exact AP3/4/5/6/7,miss",
                  counts,"exact rows",v[8],flush=True)
        assert nr==len(hists)
    print("TOTAL",total,"aggregate (D,hist) SHA256",dig.hexdigest(),flush=True)
    for j,(r,D,h) in enumerate(maxratio,2):
        print("cap",j,"worst exact ratio",r,"D",D,"target",1<<D.bit_count(),
              "demand by AP length 1..7",h,flush=True)

# Print one whole, portable certificate, independently enumerating every
# H subset D instead of using the aggregated DP.
D=325957321
G=(1<<31)-1
def rot(m,j):
    j%=31
    return ((m<<j)&G)|(m>>(31-j))
pts=[i for i in range(31) if D>>i&1]
R=sum(1<<(-i%31) for i in pts)
table=[G]
for i in pts:
    table += [m&rot(R,i) for m in table]
ws=Counter(m for m in table if m.bit_count()>=4)
rows=[]
for m,w in sorted(ws.items()):
    if any(rot(m,-i)<m for i in range(1,31) if m>>i&1):continue
    for j in range(1,16):
        if not (m&rot(m,j) or m&rot(m,2*j)):
            k=3;break
    else:
        for j in range(1,16):
            if not m&rot(m,j):k=2;break
        else:k,j=1,1
    assert all(not rot(m,j*a)&rot(m,j*b) for a,b in combinations(range(k),2))
    rows.append((m,w,j,k))
print("complete certificate D",D,"rows (m,w,step,k)",rows,
      "bound",sum(Fraction((1 if m==G else 31)*w,k) for m,w,j,k in rows),flush=True)
```
