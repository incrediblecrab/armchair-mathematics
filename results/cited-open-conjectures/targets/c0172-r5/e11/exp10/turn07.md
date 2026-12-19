```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil, time
import numpy as np
from pysat.solvers import Minisat22
from pysat.card import CardEnc, EncType

# Recheck graph 136, where the SAME fixed trace passed each pair of tests.
A=((0,1,2),(0,2,13),(0,11,12),(0,11,13),(2,3,13),(3,4,10),
   (3,10,13),(5,6,13),(5,11,13),(6,7,13),(7,8,13),(8,9,10),(8,10,13))
B=((0,1,13),(0,12,13),(1,2,13),(2,3,13),(3,4,13),(4,10,13),
   (5,6,13),(5,11,13),(6,7,13),(7,8,13),(8,9,10),(8,10,13),(11,12,13))
MA=((3,4,10),(3,10,13))
MB=((0,12,13),(5,11,13),(8,9,10),(8,10,13))
target=tuple(map(int,"0012330313"))
ring=(4,10,9,14)
def lift(f):return tuple(v if v<10 else v+4 for v in f)
faces=list(A)+list(map(lift,B))+[(18,ring[i],ring[(i+1)%4]) for i in range(4)]
for tip,f in enumerate(MA+tuple(map(lift,MB)),19):
    faces.remove(f)
    faces.extend((u,v,tip) for u,v in combinations(f,2))
N=[set() for _ in range(25)]
E=Counter()
links=[defaultdict(set) for _ in N]
for f in faces:
    for u,v in combinations(sorted(f),2):
        N[u].add(v);N[v].add(u);E[u,v]+=1
    for v in f:
        x,y=set(f)-{v};links[v][x].add(y);links[v][y].add(x)
outer=(0,12,11,5,15,16)
assert {e for e,w in E.items() if w==1}=={
    tuple(sorted((outer[i-1],v))) for i,v in enumerate(outer)}
assert set(E.values())=={1,2} and len(N)-len(E)+len(faces)==1
for v,L in enumerate(links):
    deg=sorted(map(len,L.values()))
    assert deg==([1,1]+[2]*(len(L)-2) if v in outer else [2]*len(L))
    seen=set();stack=[next(iter(L))]
    while stack:
        u=stack.pop()
        if u not in seen:seen.add(u);stack.extend(L[u]-seen)
    assert seen==set(L)
print("simple triangulated disk V,E,bounded faces,outer",len(N),len(E),len(faces),outer,flush=True)

# Independent SAT certificates on actual open neighborhoods, without any
# properness or missing-tip restriction. Bits 1,2,4 are P,Q,hole tests.
def witness(t,mask):
    def lit(v,c):return 4*v+c+1
    C=range(4)
    cl=[[lit(v,c) for c in C] for v in range(25)]
    cl.extend([-lit(v,c),-lit(v,d)] for v in range(25) for c,d in combinations(C,2))
    if t is not None:cl.extend([lit(v,c)] for v,c in enumerate(t))
    for v,ns in enumerate(N):
        bit=1 if v<5 else 2 if v<10 else 4 if v==18 else 0
        if not bit or mask&bit:
            cl.extend([lit(u,c) for u in ns for c in C if c not in S]
                      for S in combinations(C,min(3,len(ns))-1))
    with Minisat22(bootstrap_with=cl) as s:
        if not s.solve():return None
        m=set(s.get_model())
        colors=[next(c for c in C if lit(v,c) in m) for v in range(25)]
    bad=[v for v,ns in enumerate(N) if len({colors[u] for u in ns})<min(3,len(ns))]
    assert all((v<5 and not mask&1) or (5<=v<10 and not mask&2) or (v==18 and not mask&4) for v in bad)
    return ''.join(map(str,colors)),bad
print("fixed trace pair certificates (map in order 0..24, deficient vertices)",
      [(m,witness(target,m)) for m in (3,5,6,7)],flush=True)
print("unrestricted certificate",witness(None,7),flush=True)

# Count named assignments, not just feasibility. At first choose missing-color
# tips; then independently count all four choices at every tip.
def ini(x):return "{"+",".join(ini(i) if isinstance(i,(list,tuple)) else str(i) for i in x)+"}"
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using U=uint64_t;
using K=array<unsigned,3>;
int F[2][13][3]=FACES, marked[2][13]=MARKED;
int T[10],bad[16],allow[64],raw,one;
int pc(int m){return __builtin_popcount((unsigned)m);}
struct Disk{
 int ns[14][14]={},deg[14]={},need[14]={},nc=0,mt[4][3]={},incident[14]={};
 int pm[256][14]={},color[14]={},m[14]={},missing[4]={};
 vector<K> keys;vector<pair<K,unsigned>> groups;
 void init(int s){
   bool E[14][14]={};
   for(int j=0;j<13;j++){
     for(int u:F[s][j])for(int v:F[s][j])if(u!=v)E[u][v]=true;
     if(marked[s][j]){
       for(int k=0;k<3;k++){mt[nc][k]=F[s][j][k];incident[F[s][j][k]]++;}
       nc++;
     }
   }
   for(int v=0;v<14;v++){
     for(int u=0;u<14;u++)if(E[v][u])ns[v][deg[v]++]=u;
     need[v]=min(3,deg[v]+incident[v]+(v==10));
   }
   assert(need[10]==3);
   for(int z=0;z<256;z++)for(int v=0;v<14;v++)for(int u=10;u<14;u++)
       if(E[v][u])pm[z][v]|=1<<((z>>(2*(u-10)))&3);
 }
 void tips(int i){
   if(i<nc){
     int x=mt[i][0],y=mt[i][1],z=mt[i][2],a=m[x],b=m[y],c=m[z];
     for(int cs=raw?15:missing[i];cs;cs&=cs-1){
       int bit=cs&-cs;m[x]=a|bit;m[y]=b|bit;m[z]=c|bit;tips(i+1);
     }
     m[x]=a;m[y]=b;m[z]=c;return;
   }
   for(int v=11;v<14;v++)if(pc(m[v])<need[v])return;
   int t=pc(m[10]);
   unsigned cc=t>=3?15:t==2?15^m[10]:0;
   if(!cc)return;
   unsigned p=0,q=0;
   for(int j=0;j<5;j++){p|=(unsigned)bad[m[j]]<<(6*j);q|=(unsigned)bad[m[5+j]]<<(6*j);}
   keys.push_back({p,q,cc|((unsigned)color[10]<<4)});
 }
 void rows(){
   groups.clear();keys.clear();int base[14]={};
   for(int v=0;v<10;v++)color[v]=1<<T[v];
   for(int v=0;v<14;v++)for(int j=0;j<deg[v];j++){
     int u=ns[v][j];if(u<10)base[v]|=color[u];
   }
   for(int j=0;j<nc;j++)for(int a:mt[j])for(int b:mt[j])
       if(a<b && b<10 && color[a]==color[b])return;
   for(int z=0;z<256;z++){
     for(int v=10;v<14;v++)color[v]=1<<((z>>(2*(v-10)))&3);
     bool ok=true;
     for(int j=0;j<nc;j++){
       int *f=mt[j],mask=color[f[0]]|color[f[1]]|color[f[2]];
       if(pc(mask)!=3){ok=false;break;}missing[j]=15^mask;
     }
     if(!ok)continue;
     for(int v=0;v<14;v++)m[v]=base[v]|pm[z][v];
     for(int v=11;v<14;v++)if(pc(m[v])+incident[v]<need[v])ok=false;
     if(ok)tips(0);
   }
   sort(keys.begin(),keys.end());
   for(auto k:keys)if(groups.empty()||groups.back().first!=k)groups.push_back({k,1});
                  else groups.back().second++;
 }
} D[2];
void trace(){
 array<U,9> out={};
 for(int c:T)out[0]=4*out[0]+c;
 D[0].rows();
 if(!D[0].groups.empty()){
   D[1].rows();int pq=(1<<T[4])|(1<<T[9]);
   for(auto [x,n]:D[0].groups)for(auto [y,m]:D[1].groups){
     unsigned cc=x[2]&y[2]&15;if(!cc)continue;
     unsigned p=x[0]&y[0],q=x[1]&y[1];
     int pp=(p&0xffffff)?0:allow[p>>24],qq=(q&0xffffff)?0:allow[q>>24];
     int h=pc(pq|((x[2]|y[2])>>4))>=3?4:0;
     int a=pc(cc&pp),b=pc(cc&qq),c=pc(cc&pp&qq);U w=(U)n*m;
     out[h+1]+=w*(pc(cc)-a-b+c);out[h+2]+=w*(a-c);
     out[h+3]+=w*(b-c);out[h+4]+=w*c;
   }
 }
 fwrite(out.data(),sizeof(U),9,stdout);
}
void dfs(int i,int used){
 if(i==10){trace();return;}
 for(int c=0;c<=min(3,used);c++){T[i]=c;dfs(i+1,max(used,c+1));}
}
int main(int argc,char**argv){
 raw=atoi(argv[1]);D[0].init(0);D[1].init(1);
 int k=0;for(int a=0;a<4;a++)for(int b=a+1;b<4;b++,k++){
   int m=(1<<a)|(1<<b);
   for(int z=0;z<16;z++)if(!(z&~m))bad[z]|=1<<k;
   for(int j=0;j<64;j++)if(j&(1<<k))allow[j]|=m;
 }
 for(auto& z:allow)z=15^z;
 if(argc==3){for(int i=0;i<10;i++)T[i]=argv[2][i]-'0';trace();}else dfs(0,0);
}
'''
src=src.replace("FACES",ini((A,B))).replace("MARKED",ini([[int(f in m) for f in fs] for fs,m in ((A,MA),(B,MB))]))
with TemporaryDirectory() as td:
    p=Path(td);(p/"count.cc").write_text(src)
    subprocess.run([shutil.which("c++") or "g++","-std=c++17","-O3","-mpopcnt",str(p/"count.cc"),"-o",str(p/"count")],check=True)
    def run(*args,timeout):
        data=subprocess.check_output([str(p/"count"),*args],timeout=timeout)
        return np.frombuffer(data,dtype=np.uint64).reshape(-1,9).astype(np.int64)
    fixed=run("1",''.join(map(str,target)),timeout=15)[0,1:]
    print("actual named maps for fixed trace, by EXACT pass mask 0..7:",fixed.tolist(),flush=True)
    res=run("0",timeout=75)
    t=((res[:,0,None]>>(2*np.arange(9,-1,-1)))&3).astype(np.uint8)
    canonical=res[:,1:]
    weight=np.array([4,12,24,24])[t.max(1)]
    assert len(t)==43947 and weight.sum()==4**10
    def signature(counts):
        sig=np.zeros(len(counts),np.uint8)
        for j in range(8):
            sig|=np.any(counts[:,[k for k in range(8) if k&j==j]]>0,axis=1).astype(np.uint8)<<j
        return sig
    sig=signature(canonical)
    print("named full traces with all three pairs possible but not triple",int(weight[sig==127].sum()),
          "with triple",int(weight[sig==255].sum()),flush=True)
    # Minimum number of pair comparisons, each true on the given trace,
    # sufficient to exclude EVERY unrestricted successful core assignment.
    pairs=list(combinations(range(10),2))
    truth=np.array([(t[:,u]==t[:,v])==(target[u]==target[v]) for u,v in pairs]).T
    accepted=truth[canonical[:,7]>0]
    clauses=[(np.flatnonzero(~row)+1).tolist() for row in accepted]
    chosen=None
    for k in range(1,46):
        bound=CardEnc.atmost(list(range(1,46)),bound=k,top_id=45,encoding=EncType.seqcounter).clauses
        with Minisat22(bootstrap_with=clauses+bound) as s:
            if s.solve():
                model=set(s.get_model());chosen=[i for i in range(45) if i+1 in model];break
    keep=np.all(truth[:,chosen],axis=1)
    assert len(chosen)==k and not np.any(canonical[keep,7]) and np.any(sig[keep]==127)
    print("minimum target-consistent comparisons",k,
          [(u,'=' if target[u]==target[v] else '!=',v) for u,v in (pairs[j] for j in chosen)],
          "named full traces retained",int(weight[keep].sum()),flush=True)
    def totals(counts,mask):
        return (weight[mask,None]*counts[mask]).sum(0).tolist()
    print("canonical-tip maps, exact masks 0..7; unrestricted",totals(canonical,np.ones(len(t),bool)),
          "under minimum comparisons",totals(canonical,keep),flush=True)
    # Classify all 5^10 partially pinned traces; symbol 4 is a wildcard.
    box=np.zeros((5,)*10,np.uint8);flat=box.ravel();powers=5**np.arange(9,-1,-1)
    for perm in permutations(range(4)):
        code=np.array(perm,dtype=np.int64)[t]@powers
        flat[code]=sig
    for i in range(10):
        sl=[slice(None)]*10;sl[i]=4
        box[tuple(sl)]=np.bitwise_or.reduce(box.take(range(4),axis=i),axis=i)
    loc=np.argwhere(box==127)
    num=(loc!=4).sum(axis=1);low=int(num.min())
    ex=loc[np.argmin(num)]
    print("partial named traces permitting every pair but not triple, by number of fixed positions",
          dict(sorted(Counter(num.tolist()).items())),"minimum example",
          ''.join('*' if x==4 else str(x) for x in ex),flush=True)
    try:
        actual=run("1",timeout=155)
    except subprocess.TimeoutExpired:
        print("unrestricted actual-tip counting not completed; fixed actual counts and all core counts above are exact",flush=True)
    else:
        assert np.array_equal(res[:,0],actual[:,0]) and np.array_equal(signature(actual[:,1:]),sig)
        assert np.array_equal(actual[np.all(t==target,axis=1),1:][0],fixed)
        print("actual named 25-vertex maps, exact masks 0..7; unrestricted",totals(actual[:,1:],np.ones(len(t),bool)),
              "under minimum comparisons",totals(actual[:,1:],keep),flush=True)
```
