```python
import itertools, math, tempfile, pathlib, subprocess
from collections import Counter
import numpy as np
import networkx as nx

# Count the entire completed slice, and reuse the frozen 17-cell bank on
# supports 18 through 25. For the latter, certify whole cap-range classes:
# for every rectangle containing h occupied cells use the EXACT minimum
# sum of h caps compatible with [lo,hi], sum M=186, sum floor(M/4)=35.
# An accepted pair then works for every assignment in that class.
bank={5,8,11,12,13,14,19,20,22,23,24,25,26,27,28,29,30,31,32,33,34,35,
      37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,56,57,58,
      59,60,61,62,63,64,65,68,70,71,72,73,74,75,76,77,79,80,81,82,83,
      84,85,86,87,88,89,90,95,96,97,98,99,100,101,102,103}

# Counts for ordered occupied cells; the bit sets also give fast exact
# projections onto a subrectangle and its complement.
count={}
bits={}
for lo in range(1,11):
    for hi in range(lo,16):
        a=np.zeros((36,47),dtype=object)
        a[0,0]=1
        table=[tuple([1]+[0]*35)]
        for n in range(1,26):
            g=np.zeros_like(a)
            for x in range(lo,hi+1):
                b,d=divmod(x,4)
                g[b:,d:]+=a[:36-b,:47-d]
            a=g
            if n>=17:count[lo,hi,n]=int(a[35,46])
            # Encode reachable remainder sums r<=46 for each b.
            table.append(tuple(int.from_bytes(
                np.packbits(row.astype(bool),bitorder="little").tobytes(),"little") for row in a))
        bits[lo,hi]=table
def exact(lo,hi,n):
    return (count.get((lo,hi,n),0)-count.get((lo+1,hi,n),0)
            -count.get((lo,hi-1,n),0)+count.get((lo+1,hi-1,n),0))
def reverse47(mask):
    return int(format(mask,"047b")[::-1],2)
def rect_min(lo,hi,n):
    tab=bits[lo,hi]
    ans=[]
    for h in range(n+1):
        m=1000
        for b in range(36):
            z=tab[h][b]&reverse47(tab[n-h][35-b])
            if z:m=min(m,4*b+(z&-z).bit_length()-1)
        assert m<=186
        ans.append(m)
    assert ans[0]==0 and ans[-1]==186
    return ans
total17=count[1,15,17]*math.comb(25,17)
print("17 cells: cap assignments per support",count[1,15,17],
      "total distinct labeled multiplicity matrices certified",total17,flush=True)

ps=list(itertools.permutations(range(5)))
maps=np.array([[sum((m>>p[k]&1)<<k for k in range(5)) for m in range(32)] for p in ps])
w=32**np.arange(5)
def codes(v):return np.sort(maps[:,v],axis=1)@w
def tr(v):return tuple(sum((x>>j&1)<<i for i,x in enumerate(v)) for j in range(5))
def rows(a):return tuple((a>>(5*i))&31 for i in range(5))
rep={n:{} for n in range(18,26)}
for v in itertools.combinations_with_replacement(range(32),5):
    n=sum(m.bit_count() for m in v)
    if n not in rep:continue
    a=int(w@v)
    if a!=codes(v).min() or a>codes(tr(v)).min():continue
    wt=sum(120//math.prod(math.factorial(k) for k in Counter(rows(int(c))).values())
           for c in set(codes(v))|set(codes(tr(v))))
    rep[n][a]=wt
assert all(sum(g.values())==math.comb(25,n) for n,g in rep.items())

u=[]
for v in itertools.product(range(0,49,8),repeat=5):
    if sum(v)!=96:continue
    odd=[j for j in range(5) if v[j]%16]
    if not odd:y=-1; sig=tuple(sorted(v))
    elif len(odd)==4:
        y=next(j for j in range(5) if j not in odd)
        sig=(v[y],)+tuple(sorted(v[j] for j in odd))
    else:continue
    u.append((v,y,sig))
types=sorted({s for _,_,s in u})
assert len(types)==14
def pid(a,b):
    a,b=sorted((a,b));return b*(b+1)//2+a
labeled=[(v,types.index(s)) for v,y,s in u if y in (-1,4)]
assert sum(pid(a,b) in bank for _,a in labeled for _,b in labeled)==20628
print("lexicographic one-side signatures",types,"omitted template IDs",sorted(set(range(105))-bank),flush=True)

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
struct Side{int role,type;array<int,5>v{};array<short,32>t{};};
int main(){
 bool bank[105]{};int x;while(cin>>x&&x>=0)bank[x]=true;
 int ns;cin>>ns;vector<Side>s(ns);
 for(auto &z:s){
   int y;cin>>y>>z.type;z.role=y<0?31:1<<y;
   for(auto &v:z.v)cin>>v;
   for(int a=1;a<32;a++)z.t[a]=z.t[a&(a-1)]+z.v[__builtin_ctz(a)];
   assert(z.t[31]==96);
 }
 int role[32][32]{};
 for(int a=0;a<32;a++)for(int b=0;b<32;b++)for(int i=0;i<5;i++)if(a>>i&1)role[a][b]|=b<<(5*i);
 int n,nsup,ncl;
 while(cin>>n>>nsup>>ncl){
   struct Support{int wt; array<unsigned char,1024> h{};};
   vector<Support> sup(nsup);
   for(auto &v:sup){
     int code;cin>>code>>v.wt;
     for(int i=0;i<32;i++)for(int j=0;j<32;j++)for(int k=0;k<5;k++)if(i>>k&1)
       v.h[32*i+j]+=__builtin_popcount(j&(code>>(5*k))&31);
     assert(v.h[1023]==n);
   }
   for(int g=0;g<ncl;g++){
     int l,h;cin>>l>>h;
     vector<int> mass(n+1);for(auto &a:mass)cin>>a;
     int total=0,whole=0;
     for(auto &v:sup){
       short L[1024];for(int i=0;i<1024;i++)L[i]=mass[v.h[i]];
       vector<int> opt[2];
       for(int d=0;d<2;d++)for(int k=0;k<(int)s.size();k++){
         bool ok=true;
         for(int i=1;i<32&&ok;i++)ok=s[k].t[i]<=L[d?992+i:32*i+31];
         if(ok)opt[d].push_back(k);
       }
       int roles=0,all=(1<<25)-1;
       for(int r:opt[0]){
         if(!(role[s[r].role][31]&~roles))continue;
         short lim[32];fill(lim,lim+32,96);
         for(int i=1;i<32;i++)if(s[r].t[i])for(int j=0;j<32;j++)
           lim[j]=min<short>(lim[j],96+L[32*i+j]-s[r].t[i]);
         for(int c:opt[1]){
           int cv=role[s[r].role][s[c].role];
           if(!(cv&~roles))continue;
           int a=min(s[r].type,s[c].type),b=max(s[r].type,s[c].type);
           if(!bank[b*(b+1)/2+a])continue;
           bool ok=true;for(int j=0;j<32&&ok;j++)ok=s[c].t[j]<=lim[j];
           if(ok)roles|=cv;
           if(roles==all)break;
         }
         if(roles==all)break;
       }
       // Uniform labeled permutations of an orbit give uniform row/column
       // locations of the original -2 labels. Transpose preserves the bank.
       int num=v.wt*__builtin_popcount(roles);
       assert(num%25==0);
       total+=num/25;
       if(roles==all)whole+=v.wt;
     }
     cout<<n<<" "<<l<<" "<<h<<" "<<total<<" "<<whole<<"\n";
   }
 }
}
'''
inp=[" ".join(map(str,sorted(bank)))+" -1",str(len(u))]
inp.extend(" ".join(map(str,(y,types.index(sig),*v))) for v,y,sig in u)
for n in rep:
    caps=[(l,h) for l,h in bits if exact(l,h,n)>0]
    assert sum(exact(l,h,n) for l,h in caps)==count[1,15,n]
    inp.append(f"{n} {len(rep[n])} {len(caps)}")
    inp.extend(f"{a} {wt}" for a,wt in rep[n].items())
    inp.extend(" ".join(map(str,(l,h,*rect_min(l,h,n)))) for l,h in caps)
with tempfile.TemporaryDirectory() as td:
    p=pathlib.Path(td)
    (p/"cert.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17",str(p/"cert.cpp"),"-o",str(p/"cert")],check=True)
    lines=subprocess.check_output([str(p/"cert")],input="\n".join(inp)+"\n",text=True).splitlines()
res={}
for line in lines:
    n,l,h,tot,whole=map(int,line.split());res[n,l,h]=tot
for n in range(18,26):
    groups=[(l,h,t) for (j,l,h),t in res.items() if j==n]
    total=math.comb(25,n)*count[1,15,n]
    cert=sum(exact(l,h,n)*t for l,h,t in groups)
    threshold=1+max((l for l,h,t in groups if t!=math.comb(25,n)),default=0)
    print("n",n,"cap-range-certified matrices",cert,"of",total,
          "percent",round(100*cert/total,4),
          "all cap-range classes with minimum >=",threshold,"certified",
          "nonvacuous",any(l>=threshold for l,h,t in groups),flush=True)

# Exhibit an integer flow and its indexed contribution on an adversarial
# matrix from turn 9 (which survived that turn's static robust-cut bank).
code=24755627
E=[0,0,1,3,1,3,0,0,0,2,1,2,2,0,0,0,1]
M=np.zeros((5,5),dtype=int);left=5
for (i,j),e in zip([(i,j) for i in range(5) for j in range(5) if code>>(5*i+j)&1],E):
    d=min(left,2 if e==3 else 3);left-=d;M[i,j]=15-4*e-d
# Bring row -2 from position 1 to 4, while keeping row -1 at position 0.
M=M[[0,2,3,4,1]]
assert M.sum()==186 and (M>0).sum()==17 and (M//4).sum()==35
H=np.array([[(m>>j)&1 for j in range(5)] for m in range(32)])
A=np.array([[0,0,0],[0,1,1],[1,0,1],[1,1,0],[1,1,1]])
L=H@M@H.T; chosen=None
for R,a in labeled:
    rr=H@R
    if np.any(np.array(R)>M.sum(1)):continue
    ub=(96+L-rr[:,None]).min(0)
    for C,b in labeled:
        if pid(a,b) in bank and np.all(H@C<=ub):
            chosen=R,C;break
    if chosen:break
assert chosen
R,C=chosen
g=nx.DiGraph()
for i in range(5):
    g.add_edge(10,i,capacity=R[i]);g.add_edge(5+i,11,capacity=C[i])
    for j in range(5):g.add_edge(i,5+j,capacity=int(M[i,j]))
val,flow=nx.maximum_flow(g,10,11)
X=np.array([[flow[i][5+j] for j in range(5)] for i in range(5)])
v=np.r_[X.sum(1)@A,X.sum(0)@A]
assert val==X.sum()==96 and np.all((0<=X)&(X<=M)) and np.all(v%16==0)
ways=math.prod(math.comb(int(m),int(x)) for m,x in zip(M.flat,X.flat))
print("explicit positive certificate: M",M.tolist(),"X",X.tolist(),"margins",chosen,
      "ordinary coordinate sum",v.tolist(),"exact indexed contribution",ways)
```
