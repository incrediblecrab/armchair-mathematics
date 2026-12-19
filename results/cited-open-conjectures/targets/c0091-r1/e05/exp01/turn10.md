```python
import itertools as I, tempfile, subprocess
from collections import Counter, defaultdict
from pathlib import Path
import numpy as np
import networkx as nx

def fragments():
    yield 4,[(0,1),(1,2),(2,3),(3,0)]
    layer=[((0,1),)*3,((0,0),(0,1),(1,1))]
    for n in (2,4,6,8):
        new=[]; buckets=defaultdict(list)
        def add(E):
            E=tuple(sorted(tuple(sorted(e)) for e in E)); G=nx.Graph()
            for e,m in Counter(E).items(): G.add_edge(*e,m=str(m))
            k=nx.weisfeiler_lehman_graph_hash(G,edge_attr='m')
            if not any(nx.is_isomorphic(G,H,edge_match=lambda a,b:a['m']==b['m']) for H in buckets[k]):
                new.append(E); buckets[k].append(G)
        for E in layer:
            B=sorted(set(E)); G=nx.Graph()
            for e,m in Counter(E).items(): G.add_edge(*e,m=m)
            perms={tuple(B.index(tuple(sorted((p[a],p[b])))) for a,b in B)
                   for p in nx.algorithms.isomorphism.GraphMatcher(
                       G,G,edge_match=lambda a,b:a['m']==b['m']).isomorphisms_iter()}
            seen=set()
            for sub in I.combinations_with_replacement(range(len(E)),4):
                z=Counter(sub); groups=defaultdict(list)
                for i,e in enumerate(E): groups[e].append(z[i])
                key=tuple(tuple(sorted(groups[e])) for e in B)
                if key in seen or any((a==b and min(L)<2) or L.count(0)>1 for (a,b),L in zip(B,key)):continue
                seen.update(tuple(key[i] for i in p) for p in perms)
                edges=[]; t=n
                for (a,b),L in zip(B,key):
                    for k in L:
                        path=[a,*range(t,t+k),b]
                        edges.extend(zip(path,path[1:])); t+=k
                yield n+4,edges
            if n==8:continue
            for i,(a,b) in enumerate(E):
                R=E[:i]+E[i+1:]
                add(R+((a,n),(n,b),(n,n+1),(n+1,n+1)))
                add(R+((a,n),(n,n+1),(n,n+1),(n+1,b)))
                for j in range(i+1,len(E)):
                    c,d=E[j]
                    add(E[:i]+E[i+1:j]+E[j+1:]+((a,n),(n,b),(c,n+1),(n+1,d),(n,n+1)))
        layer=new

def pats(s=()):
    if len(s)==8:
        yield s;return
    for a in range(min(4,max(s,default=-1)+2)):
        if len(s)<4 or a!=s[len(s)-4]:yield from pats(s+(a,))
def canon(s):
    d={};return tuple(d.setdefault(x,len(d)) for x in s)
def line(x):return ' '.join(map(str,x))
def run(cpp,inp):
    with tempfile.TemporaryDirectory() as d:
        w=Path(d); (w/'x.cpp').write_text(cpp)
        subprocess.run(['g++','-O3','-std=c++17',str(w/'x.cpp'),'-o',str(w/'x')],check=True)
        return subprocess.run([str(w/'x')],input=('\n'.join(inp)+'\n').encode(),capture_output=True,check=True).stdout
P=list(pats()); ix={p:i for i,p in enumerate(P)}; ports=list(I.permutations(range(4)))
perm=np.array([[ix[canon(tuple(p[i] for i in r)+tuple(p[i+4] for i in r))] for p in P] for r in ports])
F=list(fragments())
T=np.frombuffer(run(r'''
#include <algorithm>
#include <cassert>
#include <cstdio>
using namespace std;
int raw[65536],can[65536],g[12][3],deg[12],n,np,col[12];unsigned char tab[868];
unsigned seen[1<<24],stamp;
void dfs(int i,int used){
 if(i==n){
  int own=0,m[4];
  for(int j=0;j<4;j++){int v=n-4+j,a=col[g[v][0]],b=col[g[v][1]];own=4*own+col[v];
   m[j]=a==b?15^(1<<a)^(1<<col[v]):(1<<a)|(1<<b);}
  unsigned k=own;for(int a:m)k=(k<<4)|a;
  if(seen[k]==stamp)return;seen[k]=stamp;
  for(int a=m[0];a;a&=a-1)for(int b=m[1];b;b&=b-1)
   for(int c=m[2];c;c&=c-1)for(int d=m[3];d;d&=d-1)
    tab[raw[(((own*4+__builtin_ctz(a))*4+__builtin_ctz(b))*4+__builtin_ctz(c))*4+__builtin_ctz(d)]]=1;
  return;
 }
 int m=(1<<min(4,used+1))-1;
 for(int k=0;k<deg[i];k++){
  int u=g[i][k];if(u<i)m&=~(1<<col[u]);
  if(deg[u]==3){int a=-1,b=-1;for(int h=0;h<3;h++)if(g[u][h]<i){b=a;a=col[g[u][h]];}
   if(b!=-1)m&=a==b?~(1<<a):(1<<a)|(1<<b);}
 }
 while(m){int a=__builtin_ctz(m);m&=m-1;col[i]=a;dfs(i+1,max(used,a+1));}
}
int main(){
 assert(scanf("%d",&np)==1 && np==868);
 for(int j=0;j<np;j++){int k=0,a;for(int i=0;i<8;i++){assert(scanf("%d",&a)==1);k=4*k+a;}can[k]=j;}
 for(int k=0;k<65536;k++){int h=0,m[4]={-1,-1,-1,-1},s=0;
  for(int j=14;j>=0;j-=2){int a=(k>>j)&3;if(m[a]<0)m[a]=s++;h=4*h+m[a];}raw[k]=can[h];}
 int nf;assert(scanf("%d",&nf)==1);
 while(nf--){int ne;assert(scanf("%d%d",&n,&ne)==2);fill(deg,deg+n,0);
  while(ne--){int a,b;assert(scanf("%d%d",&a,&b)==2);g[a][deg[a]++]=b;g[b][deg[b]++]=a;}
  stamp++;fill(tab,tab+np,0);dfs(0,0);fwrite(tab,1,np,stdout);}
}
''',[str(len(P)),*map(line,P),str(len(F)),*(line([n,len(E),*(a for e in E for a in e)]) for n,E in F)]),
np.uint8).reshape(len(F),len(P))
def bits(row):return int.from_bytes(np.packbits(row,bitorder='little'),'little')
minimum=[]; seen=set()
for i in np.argsort(T.sum(1),kind='stable'):
    if not T[i].any():continue
    orbit={bits(r) for r in T[i][perm]};r=next(iter(orbit))
    if r in seen:continue
    seen.update(orbit)
    if not any((m&r)==m for m in minimum):minimum.extend(orbit)
V=np.unpackbits(np.frombuffer(b''.join(m.to_bytes(109,'little') for m in minimum),np.uint8).reshape(-1,109),
                axis=1,bitorder='little')[:,:868]
assert len(V)==6384
pairs=list(I.permutations(range(4),2)); inv=[pairs.index(e[::-1]) for e in pairs]
# Slots 0,1 run to the two already coloured K5 sites. Slots 2,3 are read
# around the residual triangle as incoming/outgoing oriented edge states.
def project(pin):
    a,b,c,d=pin
    return np.array([[ix[canon((a,b,y,z,c,d,x,w))] for z,w in pairs] for x,y in pairs])
def mins(S):
    out=[]
    for k in sorted(set(S),key=lambda k:(k.bit_count(),k)):
        if not any((h&k)==h for h in out):out.append(k)
    return out
M=project((0,1,2,2))
masks=[bits(r) for r in V[:,M.ravel()]]
roots=mins(masks)
print("distinct pinned triangle transfers",len(set(masks)),"minimal",len(roots),
      "pinned minimal size histogram",sorted(Counter(m.bit_count() for m in roots).items()),flush=True)
# A triangle closes iff tr(ABC)>0 in the Boolean semiring. Relabel
# the first pair of pinned ports in each of the 24 possible ways.
reorder=[]
for f in ports:
    L=[pairs.index((f.index(a),f.index(b))) for a,b in pairs]
    reorder.append([12*L[i]+L[j] for i in range(12) for j in range(12)])
B=np.unpackbits(np.frombuffer(b''.join(m.to_bytes(18,"little") for m in roots),np.uint8).reshape(-1,18),
                axis=1,bitorder='little')
inp=[str(len(roots))]
for r in reorder:
    t=B[:,r].reshape(-1,12,12) @ (1<<np.arange(12,dtype=np.int32))
    inp.extend(map(line,t))
out=run(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <vector>
using namespace std;
using Mat=array<int,12>;
struct C{int j;array<unsigned long long,3> m;};
int main(){
 int n;assert(scanf("%d",&n)==1);vector<Mat> a[24];vector<C> ct[24];
 for(int f=0;f<24;f++){
  a[f].resize(n);
  for(auto &x:a[f])for(int &r:x)assert(scanf("%d",&r)==1);
  for(int j=0;j<n;j++){
   C t={j,{}};for(int u=0;u<12;u++)for(int v=0;v<12;v++)if(a[f][j][u]>>v&1){
    int k=12*v+u;t.m[k/64]|=1ull<<(k%64);}
   ct[f].push_back(t);
  }
 }
 for(int f=0;f<24;f++){
  int bad[24]={};int total[24]={};
  for(auto &A:a[0])for(auto &B:a[f]){
   array<unsigned long long,3> ab={};
   for(int i=0;i<12;i++){
    int u=0;for(int b=A[i];b;b&=b-1)u|=B[__builtin_ctz(b)];
    int k=12*i;ab[k/64]|=(unsigned long long)u<<(k%64);
    if(k%64>52)ab[k/64+1]|=(unsigned long long)u>>(64-k%64);
   }
   for(int g=0;g<24;g++){
    if(bad[g]>=1000)continue;
    for(auto &x:ct[g])if(!(ab[0]&x.m[0])&&!(ab[1]&x.m[1])&&!(ab[2]&x.m[2])){
      ++bad[g];if(bad[g]>=1000)break;
    }
   }
  }
  for(int g=0;g<24;g++)printf("%d %d %d\n",f,g,bad[g]);
 }
}
''',inp).decode()
S=[tuple(map(int,l.split())) for l in out.splitlines()]
print("globally pinned triangle types",len(S),"zero failures",sum(k==0 for _,_,k in S),
      "smallest failure counts (capped at 1000)",sorted(S,key=lambda t:t[2])[:12],flush=True)

# Check whether two arbitrary remaining sites can even supply the
# exterior-equal / own-distinct pins simultaneously at all three others.
# For each pair of literal local patterns at the last two sites, align the
# joining edge, and record the feasible choices of relative colour naming.
idx={p:j for j,p in enumerate(P)}
compatible=[set() for _ in P]; robust=[set() for _ in P]
good={(f,g) for f,g,k in S if not k}
for h,p in enumerate(P):
    for qown3 in range(4):
        # q's first 3 own colours must equal p's; its 4th is prescribed by p.
        if qown3!=p[7]:continue
        for ext in I.product(*(set(range(4))-{p[i],p[4+i]} for i in range(3))):
            q=p[:3]+(qown3,)+ext+(p[3],)
            j=idx[canon(q)];compatible[h].add(j)
            loc=[(p[i+4],ext[i],p[i],next(iter(set(range(4))-{p[i+4],ext[i],p[i]}))) for i in range(3)]
            f0=loc[0]
            fs=[ports.index(tuple(f0.index(a) for a in f)) for f in loc[1:]]
            if tuple(fs) in good:robust[h].add(j)
supp=[bits(v) for v in V.T];allv=(1<<len(V))-1
for title,R in [('proper universal pin shapes',compatible),('universally closing pin shapes',robust)]:
    N=[]
    for rr in R:
        s=0
        for j in rr:s|=supp[j]
        N.append(s)
    missing=0; examples=[]
    for i,row in enumerate(V):
        s=0
        for h in np.flatnonzero(row):
            s|=N[h]
            if s==allv:break
        missing+=(allv^s).bit_count()
        if s!=allv and len(examples)<3:examples.append((i,((allv^s)&-(allv^s)).bit_length()-1))
    print(title,"pattern pairs",sum(map(len,R)),"ordered fragment relation pairs without witness",
          missing,"of",len(V)**2,"examples",examples,flush=True)
```
