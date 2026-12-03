```python
import itertools as I, subprocess, tempfile, base64, zlib
from pathlib import Path
from collections import Counter, defaultdict
import networkx as nx
import numpy as np

def fragments():
    yield 4,[(0,1),(1,2),(2,3),(3,0)]
    layer=[((0,1),)*3,((0,0),(0,1),(1,1))]
    for n in (2,4,6,8):
        new=[]; buckets=defaultdict(list)
        def add(E):
            E=tuple(sorted(tuple(sorted(e)) for e in E)); G=nx.Graph()
            for e,m in Counter(E).items(): G.add_edge(*e,m=str(m))
            k=nx.weisfeiler_lehman_graph_hash(G,edge_attr='m')
            if any(nx.is_isomorphic(G,H,edge_match=lambda a,b:a['m']==b['m']) for H in buckets[k]): return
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
                if key in seen or any((a==b and min(L)<2) or L.count(0)>1
                                      for (a,b),L in zip(B,key)): continue
                seen.update(tuple(key[i] for i in p) for p in perms)
                edges=[]; t=n
                for (a,b),L in zip(B,key):
                    for k in L:
                        path=[a,*range(t,t+k),b]
                        edges.extend(zip(path,path[1:])); t+=k
                yield n+4,edges
            if n==8: continue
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
        yield s; return
    for a in range(min(4,max(s,default=-1)+2)):
        if len(s)<4 or a!=s[len(s)-4]: yield from pats(s+(a,))
def canon(t):
    d={};return tuple(d.setdefault(x,len(d)) for x in t)
P=list(pats()); F=list(fragments()); ix={p:i for i,p in enumerate(P)}
orders=list(I.permutations(range(4)))
perm=np.array([[ix[canon(tuple(p[i] for i in r)+tuple(p[i+4] for i in r))] for p in P] for r in orders])
def line(x):return ' '.join(map(str,x))
inp=[str(len(P)),*map(line,P),str(len(F)),*(line([n,len(E),*(a for e in E for a in e)]) for n,E in F)]
cpp=r'''
#include <algorithm>
#include <cassert>
#include <cstdio>
using namespace std;
int raw[65536],can[65536],g[12][3],deg[12],n,np,col[12];unsigned char tab[868],seed[868];
unsigned seen[1<<24],stamp;
void dfs(int i,int used){
 if(i==n){
  int own=0,m[4],h;
  for(int j=0;j<4;j++){int v=n-4+j,a=col[g[v][0]],b=col[g[v][1]];own=4*own+col[v];
   m[j]=a==b?15^(1<<a)^(1<<col[v]):(1<<a)|(1<<b);}
  unsigned k=own;for(int a:m)k=(k<<4)|a;
  if(seen[k]==stamp)return;seen[k]=stamp;
  h=own;for(int j=0;j<4;j++)h=4*h+__builtin_ctz(15^m[j]^(1<<col[n-4+j]));
  seed[raw[h]]=1;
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
  stamp++;fill(tab,tab+np,0);fill(seed,seed+np,0);dfs(0,0);
  fwrite(tab,1,np,stdout);fwrite(seed,1,np,stdout);}
}
'''
with tempfile.TemporaryDirectory() as d:
    w=Path(d); (w/'x.cpp').write_text(cpp)
    subprocess.run(['g++','-std=c++17','-O3',str(w/'x.cpp'),'-o',str(w/'x')],check=True)
    data=subprocess.run([str(w/'x')],input=('\n'.join(inp)+'\n').encode(),capture_output=True,check=True).stdout
T=np.frombuffer(data,np.uint8).reshape(len(F),2,len(P))
minimum=[]; origins=[]; distinct=set(); reps=[]
for i in np.argsort(T[:,0].sum(1),kind='stable'):
    if not T[i,0].any():continue
    orb={int.from_bytes(b,'little'):j for j,b in enumerate(np.packbits(T[i,0][perm],axis=1,bitorder='little'))}
    r=next(iter(orb))
    if r in distinct:continue
    distinct.update(orb)
    if any((m&r)==m for m in minimum):continue
    minimum.extend(orb);origins.extend((i,j) for j in orb.values()); reps.append(i)
assert (len(reps),len(minimum),len(distinct))==(374,6384,31936)
g6=[]
for i in reps:
    n,E=F[i]; g=nx.Graph();g.add_nodes_from(range(n));g.add_edges_from(E)
    g6.append(nx.to_graph6_bytes(g,header=False).decode().strip())
print("minimal graph6 list, zlib + b85",
      base64.b85encode(zlib.compress('\n'.join(g6).encode(),9)).decode(),flush=True)
V=np.array([T[i,0][perm[j]] for i,j in origins])
D=np.array([T[i,1][perm[j]] for i,j in origins])
# A template fixes (own, one extra forbidden) at all ports up to renaming;
# each of its 16 exterior choices is therefore individually realizable.
S=np.zeros((len(P),len(P)),np.uint8)
for h,p in enumerate(P):
    for e in I.product(*(set(range(4))-{p[j],p[4+j]} for j in range(4))):
        S[h,ix[canon(p[:4]+e)]]=1
def greedy(pool):
    rem=np.arange(len(pool)); chosen=[]
    while len(rem):
        h=int(pool[rem].sum(0).argmax()); kept=rem[pool[rem,h]!=0]
        assert len(kept)
        chosen.append((h,kept))
        rem=rem[pool[rem,h]==0]
    return chosen
# Include a template even if different interior colourings supply its 16 choices.
Q=np.array([V[:,np.flatnonzero(s)].all(1) for s in S],np.uint8).T
assert np.all(D<=Q)
for title,X in [('pattern',V),('native template',D),('semantic template',Q)]:
    groups=greedy(X)
    print(title,"cover length",len(groups),"first 60 (pattern, new rows, size of common relation)",
          [(j,len(r),int(V[r].all(0).sum())) for j,r in groups[:60]],flush=True)
for a,b in [(0,1)]:
    space=sorted({canon((p[a],p[b],p[4+a],p[4+b])) for p in P})
    for s in space:
        idx=[j for j,p in enumerate(P) if canon((p[a],p[b],p[4+a],p[4+b]))==s]
        x=V[:,idx].sum(1)
        print("two prescribed ports",s,"absent in",int((x==0).sum()),"min & median supported full patterns",
              int(x.min()),int(np.median(x)),flush=True)

# Choose a small group at each of the first three sites. Compute the exact
# attainable relation on the remaining two sites, without picking their fragments.
G=greedy(Q)
groups=[V[r].all(0) for h,r in G]
# Cut-edge word alphabet: 12 ordered pairs. Slots at each vertex are in
# increasing order of the four other K5 vertex labels.
pair=list(I.permutations(range(4),2)); inv=[pair.index((b,a)) for a,b in pair]
def lit(p,f):
    return tuple(pair.index((f[p[i]],f[p[4+i]])) for i in range(4))
pidx={lit(p,f):j for j,p in enumerate(P) for f in I.permutations(range(4))}
pword=np.array([pidx[r] for r in I.product(range(12),repeat=4)],np.int32).reshape((12,)*4)
allp=[[] for p in P]
for r,h in pidx.items(): allp[h].append(r)
Tup=[]
for g in groups:
    r=[a for h in np.flatnonzero(g) for a in allp[h]]
    by1=defaultdict(list);by2=defaultdict(list)
    for x in r:by1[x[0]].append(x);by2[x[:2]].append(x)
    Tup.append(([lit(P[h],range(4)) for h in np.flatnonzero(g)],by1,by2))
# Sets of minimal tables accepting each individual pattern.
supports=[int.from_bytes(b,'little') for b in np.packbits(V.T,axis=1,bitorder='little')]
ALL=(1<<len(V))-1
def universal(x,y,z):
    cols=[0]*868
    for a in Tup[x][0]:
        for b in Tup[y][1][inv[a[0]]]:
            for c in Tup[z][2][inv[a[1]],inv[b[1]]]:
                U=pword[inv[a[2]],inv[b[2]],inv[c[2]]]
                W=pword[inv[a[3]],inv[b[3]],inv[c[3]]]
                for h,j in zip(U,W[inv]):
                    cols[int(j)]|=1<<int(h)
    rows=[0]*868;good=0; pairs=0
    for j,k in enumerate(cols):
        u=0;pairs+=k.bit_count()
        while k:
            bit=k&-k;k-=bit; u|=supports[bit.bit_length()-1]
            if u==ALL:break
        rows[j]=u
        if u==ALL:good|=supports[j]
    if good==ALL:return pairs,True,True,None
    k=ALL^good
    while k:
        bit=k&-k;k-=bit;v=bit.bit_length()-1;u=0
        for j in np.flatnonzero(V[v]):
            u|=rows[j]
            if u==ALL:break
        if u!=ALL:return pairs,False,False,(v,((ALL^u)&-(ALL^u)).bit_length()-1)
    return pairs,False,True,None
import random,time
rnd=random.Random(3109);start=time.monotonic()
cases=[(0,0,0),*(tuple(rnd.randrange(len(G)) for _ in range(3)) for _ in range(350))]
stats=Counter()
for x,y,z in cases:
    if time.monotonic()-start>55:break
    n,suff,cert,miss=universal(x,y,z)
    stats[suff,cert]+=1
    if sum(stats.values())<=12:print("three groups -> arbitrary last two",x,y,z,n,suff,cert,miss,flush=True)
print("separator summary (common hit, exact universal, frequency)",sorted(stats.items()),flush=True)
```
