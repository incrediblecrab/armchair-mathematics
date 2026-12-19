```python
from pathlib import Path
import sys, subprocess, shutil, json, time
w = Path("n54_exact")
sys.path.insert(0,str(w.resolve()))
from ell import subwindow_bounds

# Independently enumerate the 52-window equality masks before using any
# uniqueness assertion. Q(51)=11 forces both endpoints of such a mask.
# Emit masks in index coordinates, not modulo translation or reflection.
src = r'''
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using U=uint64_t;
struct Bound {U m;int n;};
std::vector<U> forbid[54];
std::vector<Bound> bounds[54];
int N;
U fixedM, domain;
long long visits=0, leaves=0;
FILE* out;
void walk(U x, U left,int need) {
  ++visits;
  if (!need) { ++leaves; fprintf(out,"%llu\n",(unsigned long long)x); return; }
  while (__builtin_popcountll(left)>=need) {
    U b=left&-left; left-=b;
    int i=__builtin_ctzll(b);
    U z=x|b;
    bool ok=true;
    for (U m:forbid[i]) if ((z&m)==m) {ok=false;break;}
    if (!ok) continue;
    for (auto k:bounds[i])
      if (__builtin_popcountll(z&k.m)>k.n ||
          __builtin_popcountll(left&~k.m)+k.n-__builtin_popcountll(z&k.m)<need-1) {
        ok=false;break;
      }
    if (ok) walk(z,left,need-1);
  }
}
int main(int argc,char** argv){
  N=atoi(argv[1]); int target=atoi(argv[2]);
  fixedM=strtoull(argv[3],nullptr,10);domain=strtoull(argv[4],nullptr,10);
  out=fopen(argv[5],"w");
  int nr; scanf("%d",&nr);
  for(int j=0;j<nr;++j){ unsigned long long m;scanf("%llu",&m);
    if ((m&~(fixedM|domain))!=0) continue;
    U v=m&~fixedM;
    if(!v){fclose(out);return 0;}
    forbid[63-__builtin_clzll(v)].push_back(v);
  }
  for(int i=0;i<N;++i) {
    auto& a=forbid[i];
    std::sort(a.begin(),a.end(),[](U p,U q){
      int d=__builtin_popcountll(p)-__builtin_popcountll(q);
      return d?d<0:p<q;});
    a.erase(std::unique(a.begin(),a.end()),a.end());
  }
  int nb;scanf("%d",&nb);
  for(int j=0;j<nb;++j){int l,v;scanf("%d%d",&l,&v);
    for(int s=0;s+l<=N;++s) {
      U m=((1ULL<<l)-1)<<s;
      if (__builtin_popcountll(m&fixedM)>v) {fclose(out);return 0;}
      for(int i=0;i<N;++i) if ((m>>i)&1) bounds[i].push_back({m,v});
    }
  }
  walk(fixedM,domain,target-__builtin_popcountll(fixedM));
  fclose(out);printf("nodes=%lld survivors=%lld\n",visits,leaves);
}
'''
(w/'masks.cpp').write_text(src)
cc=shutil.which("g++") or shutil.which("clang++")
assert cc, "no C++ compiler"
subprocess.run([cc,"-O3","-std=c++17",str(w/"masks.cpp"),"-o",str(w/"masks")],check=True)
rules=json.loads((w/'rules.json').read_text())
bounds=subwindow_bounds()
inp=str(len(rules))+"\n"+"\n".join(map(str,rules))+"\n"+str(len(bounds))+"\n"+"".join(f"{n} {h}\n" for n,h in bounds)
(w/'input.txt').write_text(inp)
def enum(n,target,fixed,domain,name):
    t=time.monotonic()
    p=subprocess.run([str((w/'masks').resolve()),str(n),str(target),str(fixed),
                      str(domain),str(w/name)],input=inp,text=True,capture_output=True,check=True)
    print(name,p.stdout.strip(),"seconds",round(time.monotonic()-t,2),flush=True)
    return list(map(int,(w/name).read_text().split()))
f=1|(1<<51)
M=enum(52,12,f,((1<<52)-1)^f,"equality52.txt")
def indices(m):return [i for i in range(54) if m>>i&1]
bench=sum(1<<j for j in (0,1,2,5,7,12,15,22,26,35,40,51))
rev=lambda m,n:sum(1<<(n-1-i) for i in range(n) if m>>i&1)
print("equality52 reflection classes",sum(m<=rev(m,52) for m in M),
      "benchmark and reflection present",bench in M,rev(bench,52) in M)
for e in (52,53):
    extra=1<<e
    bad=[r for r in rules if r&extra and r&~(((1<<52)-1)|extra)==0]
    B=[m|extra for m in M if not any((r&m)==(r^extra) for r in bad)]
    # Include window bounds for length 54; in particular a shifted 51-window.
    B=[m for m in B if all((m&(((1<<n)-1)<<s)).bit_count()<=v
                            for n,v in bounds for s in range(55-n))]
    (w/f"escape{e}.txt").write_text("".join(f"{m}\n" for m in B))
    print("non-four-anchor masks with 12 in prefix and lone tail hit",e,
          len(B),"first example",indices(B[0]) if B else None,flush=True)
f4=1|2|(1<<52)|(1<<53)
A=enum(54,13,f4,((1<<54)-1)^f4,"anchored.txt")
print("four-anchor reflection classes",sum(m<=rev(m,54) for m in A))
```
