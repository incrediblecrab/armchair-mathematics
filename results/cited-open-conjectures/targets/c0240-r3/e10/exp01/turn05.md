```python
from pathlib import Path
from tempfile import TemporaryDirectory
from math import comb
from fractions import Fraction
import hashlib, shutil, subprocess, time

# Complete the scan: compute exact orbit weights on every class that fails
# the cheap screen. Certificate records are (D, representative, w, shiftbits);
# their rational packing weights are |orbit|*w/popcount(shiftbits).
src = r'''
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using U=uint32_t; using L=uint64_t;
constexpr U G=0x7fffffffu;
U bit(int i){return 1u<<i;}
U rot(U m,int t){return ((m<<t)&G)|(m>>(31-t));}
int pc(U m){return __builtin_popcount(m);}
int ix(U b){return __builtin_ctz(b);}
bool representative(U m){
 for(U z=m&~1u;z;z&=z-1)if(rot(m,31-ix(z))<m)return false;
 return true;
}
U adj[31],cache[32768],perm[31][4][256];
int inv[31];
L tail5[32];
U findpack(U c,int k){
 if(!k)return 0;
 while(pc(c)>=k){
  U b=c&-c;c^=b;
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
struct Shape{int i,j,k;U factor;};
std::vector<Shape> shapes[5];
void shape(int h,int i,int j,int k){
 U t=1|bit(i)|bit(j)|bit(k);
 if(representative(t))shapes[h].push_back({i,j,k,h==4?420u/pc(packing(t)):0});
}
void init(){
 shape(1,0,0,0);
 for(int i=1;i<31;++i){
  shape(2,i,0,0);
  for(int j=i+1;j<31;++j){
   shape(3,i,j,0);
   for(int k=j+1;k<31;++k)shape(4,i,j,k);
  }
 }
 if(shapes[4].size()!=1015)std::abort();
 for(int n=0;n<=31;++n){
  L choose=1,low=1;
  for(int j=1;j<=4&&j<=n;++j){choose=choose*(n-j+1)/j;low+=choose;}
  tail5[n]=(1ull<<n)-low;
 }
 for(int a=1;a<31;++a){
  for(int b=1;b<31;++b)if(a*b%31==1)inv[a]=b;
  for(int j=0;j<4;++j)for(int v=1;v<256;++v){
   int i=8*j+ix(v);
   perm[a][j][v]=perm[a][j][v&(v-1)]|(i<31?bit(a*i%31):0);
  }
 }
}
U mix(U x){x^=x>>16;x*=0x7feb352dU;x^=x>>15;x*=0x846ca68bU;return x^(x>>16);}
struct Row{U m,w;};
struct States{
 std::vector<Row>a;
 std::vector<U> tab=std::vector<U>(1024,0);
 void rehash(){
  tab.assign(2*tab.size(),0);
  for(U i=0;i<a.size();++i){
   U j=mix(a[i].m)&(tab.size()-1);
   while(tab[j])j=(j+1)&(tab.size()-1);
   tab[j]=i+1;
  }
 }
 void add(U m,U w){
  U j=mix(m)&(tab.size()-1);
  while(tab[j]){
   Row&r=a[tab[j]-1];
   if(r.m==m){r.w+=w;return;}
   j=(j+1)&(tab.size()-1);
  }
  tab[j]=a.size()+1;a.push_back({m,w});
  if(a.size()*10>tab.size()*7)rehash();
 }
};
FILE*cert;
struct Stat{L counts[5]={},maxBound=0,dpMax=0,dpRows=0;U maxD=0,dpD=0;};
Stat stats[32];
void exact(U D,L &raw,L &cost,L &rows){
 U R=0;
 for(U z=D;z;z&=z-1)R|=bit((31-ix(z))%31);
 States F;F.add(G,1);std::vector<U> old;
 for(U z=D;z;z&=z-1){
  U W=rot(R,ix(z));size_t n=F.a.size();old.resize(n);
  for(size_t i=0;i<n;++i)old[i]=F.a[i].w;
  for(size_t i=0;i<n;++i){
   U q=F.a[i].m&W;if(pc(q)>=4)F.add(q,old[i]);
  }
 }
 raw=cost=rows=0;
 L anchored=0,recovered=0;
 for(Row r:F.a){
  U m=r.m,w=r.w;anchored+=w;
  if(!representative(m))continue;
  U s=packing(m),k=pc(s),used=0;
  for(U z=s;z;z&=z-1){
   U q=rot(m,ix(z));if(used&q)std::abort();used|=q;
  }
  if(420%k)std::abort();
  L a=L(w)*(m==G?1:31);
  raw+=a;cost+=a*(420/k);++rows;
  recovered+=L(w)*(m==G?1:pc(m));
  U record[]={D,m,w,s};
  if(fwrite(record,sizeof(U),4,cert)!=4)std::abort();
 }
 if(anchored!=recovered)std::abort();
}
void screen(U D){
 int d=pc(D);L target=1ull<<d;
 U r[31];for(int i=0;i<31;++i)r[i]=rot(D,i);
 U eligible[1176];int used=0;L tail=0,wt=0;
 for(int h=1;h<=4;++h)for(auto p:shapes[h]){
  U c=D&r[p.i]&r[p.j]&r[p.k];int s=pc(c);
  if(s>=4){
   eligible[used++]=c;
   if(h==4){tail+=tail5[s];wt+=tail5[s]*p.factor;}
  }
 }
 L scaled=420*(1+31*(L(used)+tail));
 int cat=0;auto &st=stats[d];
 if(scaled>420*target){
  L small=0;
  for(int i=0;i<used;++i)small+=420/pc(packing(eligible[i]));
  scaled=420+31*(small+wt);
  cat=1;
  if(scaled>420*target){
   L raw,cost,rows;exact(D,raw,cost,rows);
   if(cost>scaled)std::abort();
   st.dpRows+=rows;
   if(cost>st.dpMax){st.dpMax=cost;st.dpD=D;}
   scaled=cost;
   cat=raw<=target?2:cost<=420*target?3:4;
   if(cat==4)printf("MISS %u %d %llu %llu\n",D,d,(unsigned long long)raw,
                     (unsigned long long)cost);
  }
 }
 ++st.counts[cat];
 if(st.maxBound<scaled){st.maxBound=scaled;st.maxD=D;}
}
U mul(U a,U m){
 return perm[a][0][m&255]|perm[a][1][(m>>8)&255]|
        perm[a][2][(m>>16)&255]|perm[a][3][m>>24];
}
int main(int argc,char**argv){
 if(argc!=3)return 1;
 int k=std::atoi(argv[1]);init();cert=fopen(argv[2],"wb");if(!cert)return 2;
 std::vector<L> seen(1u<<23,0);
 U v=(1u<<(k-2))-1;
 while(v<(1u<<29)){
  U A=(v<<2)|3;
  if(!(seen[v>>6]&(1ull<<(v&63)))){
   U images[31];for(int i=1;i<31;++i)images[i]=mul(i,A);
   for(U za=A;za;za&=za-1){
    int a=ix(za);
    for(U z=A^bit(a);z;z&=z-1){
     int u=inv[(31+ix(z)-a)%31];
     U m=rot(images[u],(31-a*u%31)%31);
     if((m&3)!=3||m<A)std::abort();
     U id=m>>2;seen[id>>6]|=1ull<<(id&63);
    }
   }
   screen(A);if(k>=4)screen(G^A);
  }
  if(!v)break;
  U lo=v&-v,hi=v+lo;v=hi|(((v^hi)>>2)/lo);
 }
 if(fclose(cert))return 3;
 for(int d:{k,31-k}){
  auto &s=stats[d];if(!s.maxD)continue;
  printf("STAT %d",d);
  for(L n:s.counts)printf(" %llu",(unsigned long long)n);
  printf(" %llu %u %llu %u %llu\n",(unsigned long long)s.maxBound,s.maxD,
         (unsigned long long)s.dpMax,s.dpD,(unsigned long long)s.dpRows);
 }
}
'''
def burnside(k):
    s=comb(31,k)
    for a in range(2,31):
        t=next(j for j in range(1,31) if pow(a,j,31)==1)
        s+=31*sum(comb(30//t,(k-i)//t) for i in (0,1) if (k-i)%t==0)
    assert s%930==0
    return s//930

with TemporaryDirectory(prefix="cert31_") as tmp:
    root=Path(tmp)
    (root/"scan.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",
                    "-march=native",str(root/"scan.cpp"),"-o",str(root/"scan")],check=True)
    total=[0]*5
    totalrows=0
    dig=hashlib.sha256()
    start=time.monotonic()
    print("counts = screen(single,self), exact(single,self,miss); bounds below are rational",
          flush=True)
    for k in range(2,16):
        cert=root/"block.u32"
        out=subprocess.check_output([str(root/"scan"),str(k),str(cert)],
                                    text=True,timeout=max(1,245-(time.monotonic()-start)))
        blockrows=0
        for line in out.splitlines():
            if line.startswith("MISS"):
                print(line,flush=True)
                continue
            assert line.startswith("STAT")
            d,*v=map(int,line.split()[1:])
            cnt=v[:5]
            mx,D,dmx,dD,nr=v[5:]
            assert sum(cnt)==burnside(k)
            total=[a+b for a,b in zip(total,cnt)]
            blockrows+=nr
            print("d",d,cnt,"max certified bound",Fraction(mx,420),"at",D,
                  "worst exact-DP cover",Fraction(dmx,420),"at",dD,flush=True)
        assert cert.stat().st_size==16*blockrows
        totalrows+=blockrows
        with cert.open("rb") as f:
            while chunk:=f.read(1<<20):
                dig.update(chunk)
    print("TOTAL d=2..27",total,"explicit DP records",totalrows,
          "concatenated SHA256",dig.hexdigest(),"seconds",round(time.monotonic()-start,1),
          flush=True)

# For the small-|B| boundary, generate mixed disjoint-mask packings compactly
# as cosets. Check, by exact bit operations, every required disjointness
# condition for every nonzero codeword and every translate.
from itertools import combinations
from pysat.solvers import Solver
G=(1<<31)-1
def canon(B):
    if len(B)==1:return (0,)
    return min(tuple(sorted((x-a)*pow((c-a)%31,-1,31)%31 for x in B))
               for a in B for c in B if a!=c)
for b in (1,2,3):
    reps=sorted({canon(B) for B in combinations(range(31),b)})
    for B in reps:
        q=(1<<b)-1
        def var(i,x):return i*q+x
        with Solver(name="g3") as sol:
            for i in range(31):
                sol.add_clause([var(i,x) for x in range(1,q+1)])
                for x,y in combinations(range(1,q+1),2):
                    sol.add_clause([-var(i,x),-var(i,y)])
            for j,i in enumerate(B):
                sol.add_clause([var(i,1<<j)])
            for t in range(31):
                for h in range(1,q+1):
                    sol.add_clause([var((i+t)%31,x) for i in B for x in range(1,q+1)
                                    if (h&x).bit_count()%2])
            assert sol.solve(),B
            model=set(sol.get_model())
        cols=[next(x for x in range(1,q+1) if var(i,x) in model) for i in range(31)]
        C=[sum(1<<i for i,x in enumerate(cols) if (h&x).bit_count()%2)
           for h in range(q+1)]
        ts=[sum(1<<((i+t)%31) for i in B) for t in range(31)]
        assert len(set(C))==1<<b and C[0]==0 and all(c&T for c in C[1:] for T in ts)
        print("mixed packing B",B,"basis", [C[1<<i] for i in range(b)],
              "cosets",1<<(31-b),flush=True)
```
