```python
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import combinations
from functools import lru_cache
from fractions import Fraction
from collections import Counter
import hashlib, shutil, subprocess, time

# Self-contained: no files from an earlier sandbox are needed.
source = r'''
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using U=uint32_t; using L=uint64_t;
constexpr U G=0x7fffffffu;
U rot(U m,int t){return ((m<<t)&G)|(m>>(31-t));}
int pc(U m){return __builtin_popcount(m);}
int ix(U b){return __builtin_ctz(b);}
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
U adj[31],cache[32768];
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
 // f is symmetric under negation and contains 0: bits 1..15 determine f.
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
 for(U z=D;z;z&=z-1)R|=1u<<((31-ix(z))%31);
 States F;F.add(G,1);std::vector<U> old;
 for(U z=D;z;z&=z-1){
  U W=rot(R,ix(z));size_t n=F.a.size();old.resize(n);
  for(size_t i=0;i<n;++i)old[i]=F.a[i].w;
  for(size_t i=0;i<n;++i){
   U q=F.a[i].m&W;
   if(pc(q)>=4)F.add(q,old[i]);
  }
  if(F.a.size()>6000000){printf("CAP %zu\n",F.a.size());return 0;}
 }
 FILE*out=fopen(argv[2],"wb");if(!out)return 2;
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
  if(420%k)return 4;
  cost+=demand*(420/k);hist[pc(m)]+=demand;++norb;
  U record[3]={m,w,s};
  if(fwrite(record,sizeof(U),3,out)!=3)return 5;
 }
 if(fclose(out)||inc1!=inc2)return 6;
 printf("OK %zu %llu %llu %llu",F.a.size(),(unsigned long long)norb,
        (unsigned long long)raw,(unsigned long long)cost);
 for(int i=4;i<=31;++i)printf(" %llu",(unsigned long long)hist[i]);
 puts("");
}
'''
G = 2**31-1
inv = [0]+[pow(i,-1,31) for i in range(1,31)]
def canonical(B):
    return min(sum(1 << ((x-a)*inv[(c-a)%31]%31) for x in B)
               for a in B for c in B if a != c)

def reps(b):
    ans = set()
    seen = set()
    for E in combinations(range(2,31),b-2):
        B = (0,1)+E
        m = sum(1<<x for x in B)
        if m not in seen:
            orbit = {sum(1<<((x-a)*inv[(c-a)%31]%31) for x in B)
                     for a in B for c in B if a!=c}
            seen.update(orbit)
            ans.add(min(orbit))
    return sorted(ans)

@lru_cache(None)
def size_prices(sizes):
    pats=[]
    def visit(i,left,row):
        if i==len(sizes):
            pats.append(row)
        else:
            k=sizes[i]
            for j in range(left//k+1):
                visit(i+1,left-k*j,row+(j,))
    visit(0,31,())
    return pats

def obstruction(hist):
    import numpy as np
    from scipy.optimize import linprog
    sizes=tuple(i+4 for i,h in enumerate(hist) if h)
    w=[hist[i-4] for i in sizes]
    pats=size_prices(sizes)
    res=linprog(-np.array(w,dtype=float)/max(w),A_ub=pats,
                b_ub=np.ones(len(pats)),bounds=(0,None),method="highs")
    assert res.success
    v=[max(Fraction(),Fraction(x).limit_denominator(10000)) for x in res.x]
    den=max(sum(n*q for n,q in zip(p,v)) for p in pats)
    v=[q/den for q in v]
    return sum(h*q for h,q in zip(w,v)),[(k,str(q)) for k,q in zip(sizes,v) if q]

start=time.monotonic()
with TemporaryDirectory(prefix="pack31_") as tmp:
    root=Path(tmp)
    (root/"p.cpp").write_text(source)
    exe=root/"p"
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",
                    "-march=native",str(root/"p.cpp"),"-o",str(exe)],check=True)
    for b in (4,5,6):
        allB=reps(b)
        if b==4:
            special=canonical(tuple(i for i in range(31) if not (1996480510>>i)&1))
            allB.remove(special)
            allB.insert(0,special)
        target=1<<(31-b)
        stats=Counter()
        worst=None
        dig=hashlib.sha256()
        failed=[]
        print("BEGIN b",b,"classes",len(allB),"target",target,flush=True)
        for i,B in enumerate(allB):
            remain=255-(time.monotonic()-start)
            if remain<3: break
            cert=root/"rows.u32"
            try:
                line=subprocess.check_output([str(exe),str(G^B),str(cert)],
                                             text=True,timeout=remain).split()
            except subprocess.TimeoutExpired:
                print("time limit before finishing B",B,flush=True)
                break
            if line[0]=="CAP":
                stats["resource cap"]+=1
                print("CAP",B,line[1],flush=True)
                continue
            assert line[0]=="OK"
            states,orbits,raw,cost,*hist=map(int,line[1:])
            assert sum(hist)==raw and cert.stat().st_size==12*orbits
            h=hashlib.file_digest(cert.open("rb"),"sha256").hexdigest()
            dig.update(f"{B}:{h}\n".encode())
            cat="singleton" if raw<=target else "self" if cost<=420*target else "unresolved"
            stats[cat]+=1
            if worst is None or cost>worst[0]:
                worst=(cost,B,raw,states,orbits,h)
            if cat=="unresolved":
                lo,v=obstruction(hist)
                failed.append((B,str(Fraction(cost,420)),str(lo)))
                if len(failed)<=4 or lo>target:
                    print("MISS",B,"D",G^B,"size-dual",lo,"prices",v,
                          "hist",[(k+4,h0) for k,h0 in enumerate(hist) if h0],flush=True)
            if i==0 or (i+1)%25==0:
                print("progress",i+1,"B",B,"states/orbits/raw",states,orbits,raw,
                      "cover",str(Fraction(cost,420)),dict(stats),flush=True)
        print("END b",b,"covered/processed/class counts",dict(stats),len(allB),
              "worst (420*cost,B,raw,states,orbits,rows SHA256)",worst,
              "aggregate SHA256",dig.hexdigest(),"first misses",failed[:12],
              "elapsed",round(time.monotonic()-start,1),flush=True)
        if sum(stats.values())<len(allB):break
```
