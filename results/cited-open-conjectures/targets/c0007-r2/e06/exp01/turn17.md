```python
from itertools import combinations as cb, combinations_with_replacement as cwr
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import subprocess, shutil, time
import networkx as nx

start=time.monotonic()
def bits(t):
    while t:
        b=t&-t
        yield b.bit_length()-1
        t^=b
def adj(n,m):
    g=[0]*n
    for k,(i,j) in enumerate(cb(range(n),2)):
        if m>>k&1: g[i]|=1<<j; g[j]|=1<<i
    return tuple(g)
def nxg(g):
    Q=nx.Graph(); Q.add_nodes_from(range(len(g)))
    Q.add_edges_from((i,j) for i,j in cb(range(len(g)),2) if g[i]>>j&1)
    return Q
def canon(g):
    def go(cells):
        while True:
            rr=[]
            for cell in cells:
                d=defaultdict(int)
                for i in bits(cell): d[tuple((g[i]&s).bit_count() for s in cells)]|=1<<i
                rr.extend(d[k] for k in sorted(d))
            if len(rr)==len(cells): break
            cells=rr
        for k,s in enumerate(cells):
            if s&(s-1)==0: continue
            rep=[]
            for i in bits(s):
                if not any(not (g[i]^g[j])&~((1<<i)|(1<<j)) for j in rep): rep.append(i)
            if len(rep)>1:
                return min(go(cells[:k]+[1<<i,s^(1<<i)]+cells[k+1:]) for i in rep)
        o=[i for s in cells for i in bits(s)]
        return sum(1<<k for k,(i,j) in enumerate(cb(o,2)) if g[i]>>j&1)
    return go([(1<<len(g))-1])

# A regular red K4 with a 12-side T has its opposite two roots c,d
# inside T. Their total blue cut degrees are d_T(c)-4,d_T(d)-4,
# each <=1. Without disjoint 12-sides they must each have one, to
# DISTINCT x,y. The other 11 vertices U are red to c,d and triangle-free.
# Its two original roots r,s are red-complete to T. Hence BOTH cross
# degrees of c,d and r,s in the T--U blue cut are ZERO.
#
# Enumerate every possible U, even ones with no AP6-free order. Root at
# a vertex of maximum degree d=4 or 5: f(11)=21 excludes smaller d.
B12=(690332722468341632,690332756827817856,1266793370056771200,
     2399619726634821440,690332756828080000)
bases11=set()
for d in (4,5):
    m=10-d; raw=0
    for G in nx.graph_atlas_g():
        if len(G)!=m: continue
        G=nx.convert_node_labels_to_integers(G)
        h=tuple(sum(1<<j for j in G[i]) for i in range(m))
        if any(h[i]&h[j] for i,j in G.edges()): continue
        ind=[s for s in range(1<<m) if not any(h[i]&s for i in bits(s))]
        if max(map(int.bit_count,ind))>=5: continue
        rows=[s for s in ind if s.bit_count()<=d-1]
        for rr in cwr(rows,d):
            ne=d+G.number_of_edges()+sum(map(int.bit_count,rr))
            if ne<21 or ne>11*d//2: continue
            if any(h[j].bit_count()+sum(t>>j&1 for t in rr)>d for j in range(m)): continue
            if any(s.bit_count()+sum(not(r&s) for r in rr)>5 for s in ind): continue
            g=[(v<<d)|(1<<10) for v in rr]+[v<<d for v in h]+[(1<<d)-1]
            for i,t in enumerate(rr):
                for j in bits(t): g[d+j]|=1<<i
            bases11.add(canon(tuple(g))); raw+=1
    print("triangle-free 11, max degree",d,"labelled rows",raw,"cumulative classes",len(bases11),flush=True)

# Each half is a fixed triangle-free graph W, with an ordered pair of
# roots. Prescribe red adjacencies to x,y at those two roots. For U,
# a root has 12 red neighbours in T, so its internal degree plus its
# number of red adjacencies to x,y is five. r,s cannot share a red x or y.
jobs=[]
for n,ms in ((12,B12),(11,sorted(bases11))):
    for bm in ms:
        g=adj(n,bm); Q=nxg(g)
        au=list(nx.algorithms.isomorphism.GraphMatcher(Q,Q).isomorphisms_iter())
        for c in range(n):
            for d in bits(g[c]):
                if min((p[c],p[d]) for p in au)!=(c,d): continue
                for xc in range(4):
                    for xd in range(4):
                        if n==12:
                            if (xc,xd)!=(1,2) or min(g[c].bit_count(),g[d].bit_count())!=5: continue
                        else:
                            if xc&xd or g[c].bit_count()+xc.bit_count()!=5 or g[d].bit_count()+xd.bit_count()!=5: continue
                        jobs.append((n,bm,g,c,d,xc,xd))
print("rooted half jobs",Counter(j[0] for j in jobs),flush=True)

# Enumerate the two red neighbourhoods W_x,W_y and every vertex
# deficit on W. For vertex i, its remaining blue degree h_i into the
# opposite side is exactly d_W(i)+|Opp|-17+red_D(i)+deficit_i.
# For v=x,y, each red edge of W_v must hit a vertex cover of Opp_v
# via its two blue cut rows, or those two red edges and v form K5.
# Covers must avoid every zero-capacity vertex on their own side.
# Also store the forced members of all such covers: neighbours in W_v
# of zero-capacity vertices. Every red edge of Opp_v must send a blue
# edge to EACH forced member, not merely enough edges in aggregate.
cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <unordered_set>
#include <vector>
using namespace std;
int n,g[12],deg[12],ordr[12],twin[12],cap[12],red[12],df[12],al[4096],nb[4096];
int rt[2],fixr[2],bcost,emin,full,ed,limit;
using Sig=array<int,13>;
struct Hash {size_t operator()(const Sig&z)const{size_t h=0;for(int x:z)h=h*239+x+1;return h;}};
unordered_set<Sig,Hash> out;
int pc(int s){return __builtin_popcount((unsigned)s);}
void visit(int pos,int used,int sx,int sy,int zeros){
 if(pos==n){
   if(n==12 && used<emin)return;
   int A[2]={sx,sy},tau[2],lam[2],forced[2],avail[2];
   for(int v=0;v<2;v++){
     int s=A[v],z=s&zeros,F=s&nb[z];
     if(z&F)return;
     int rest=s&~(F|z);
     tau[v]=pc(F)+pc(rest)-al[rest];
     // U+v or T+v would be triangle-free on 12 or 13 vertices.
     if(!tau[v])return;
     int low=60,mn=60;
     for(int t=F;t;t&=t-1)mn=min(mn,cap[__builtin_ctz(t)]);
     for(int t=s;t;t&=t-1){
       int i=__builtin_ctz(t);
       for(int q=g[i]&s&~((2<<i)-1);q;q&=q-1)
         low=min(low,cap[i]+cap[__builtin_ctz(q)]);
     }
     lam[v]=low;forced[v]=mn;
     int mx=0;for(int t=s;t;t&=t-1)mx=max(mx,cap[__builtin_ctz(t)]);
     avail[v]=mx;
   }
   int cross=2*ed+n*(8-n)+used-(n-pc(sx))-(n-pc(sy));
   Sig z={used,n-pc(sx),n-pc(sy),cross,tau[0],tau[1],lam[0],lam[1],
          forced[0],forced[1],avail[0],avail[1],ed};
   out.insert(z);return;
 }
 int i=ordr[pos],j=twin[pos];
 for(int a=0;a<4;a++){
   if(pos<2 && a!=fixr[pos])continue;
   int base=deg[i]+(23-n)-17+pc(a);
   for(int d=max(0,-base);used+d<=limit;d++){
     int h=base+d;
     if(pos<2 && (h||d))continue;
     if(j>=0 && 16*a+d<16*red[j]+df[j])continue;
     // Two zero rows adjacent and red to the same v would forbid
     // all red edges on the opposite side's red v-neighbourhood.
     if(!h && (g[i]&zeros&((a&1?sx:0)|(a&2?sy:0))))continue;
     if(n==12){
       int q=h+2-pc(a); bool bad=false;
       for(int k=0;k<pos;k++){
         int u=ordr[k];if(!(g[i]>>u&1))continue;
         if(h+cap[u]+pc((~(a&red[u]))&3)<2){bad=true;break;}
       }
       if(bad)continue;
     }
     cap[i]=h;red[i]=a;df[i]=d;
     visit(pos+1,used+d,sx|((a&1)?1<<i:0),sy|((a&2)?1<<i:0),zeros|(!h?1<<i:0));
   }
 }
}
int main(){
 int N;scanf("%d",&N);
 for(int ix=0;ix<N;ix++){
   scanf("%d%d%d%d%d",&n,&rt[0],&rt[1],&fixr[0],&fixr[1]);
   ed=0;for(int i=0;i<n;i++){scanf("%d",&g[i]);deg[i]=pc(g[i]);ed+=deg[i];}ed/=2;
   emin=n==12?60-2*ed:0;limit=n==12?5:3;
   ordr[0]=rt[0];ordr[1]=rt[1];int k=2;
   for(int i=0;i<n;i++)if(i!=rt[0]&&i!=rt[1])ordr[k++]=i;
   for(int i=0;i<n;i++){twin[i]=-1;for(int j=2;j<i;j++){
     int a=ordr[i],b=ordr[j];
     if(!((g[a]^g[b])&~((1<<a)|(1<<b))))twin[i]=b;
   }}
   al[0]=nb[0]=0;full=(1<<n)-1;
   for(int t=1;t<=full;t++){int u=t&(t-1),i=__builtin_ctz(t);
     al[t]=max(al[u],1+al[u&~g[i]]);nb[t]=nb[u]|g[i];
   }
   out.clear();visit(0,0,0,0,0);
   printf("%d %zu\n",ix,out.size());
   for(auto &z:out){for(int a:z)printf("%d ",a);putchar('\n');}
 }
}
'''
# The forced minimum must be >= the opposite minimum cover size,
# since the other endpoint of the witnessing red edge has zero rows.
# Return spectra only, not half-colourings; matches remain just candidates.
compiler=shutil.which("g++") or shutil.which("clang++")
if not compiler:
    print("native enumerator unavailable; rooted census only",flush=True)
else:
    with TemporaryDirectory(prefix="ap6half-",dir=".") as td:
        p=Path(td).resolve()
        (p/"half.cpp").write_text(cpp)
        subprocess.run([compiler,"-O3","-std=c++17",str(p/"half.cpp"),"-o",str(p/"half")],check=True)
        # Collect all half types, but only retain distinct signatures
        # across rooted graphs. Bin U signatures by the invariants
        # that determine the two remaining vertex deficits and cut size.
        spec={12:set(),11:set()}; byid=Counter()
        # Process T first, then reject U signatures immediately if
        # no T signature even has compatible degree/cover totals.
        bycut=defaultdict(list); matches=set(); livejobs=Counter(); complete=True
        for ix,(n,bm,g,c,d,xc,xd) in enumerate(jobs):
            if time.monotonic()-start>255:
                print("stopped before half job",ix,"of",len(jobs),flush=True); complete=False; break
            inp="1\n"+" ".join(map(str,(n,c,d,xc,xd)+g))+"\n"
            result=subprocess.run([str(p/"half")],input=inp,text=True,stdout=subprocess.PIPE,check=True)
            lines=result.stdout.splitlines(); assert int(lines[0].split()[1])==len(lines)-1
            ss={tuple(map(int,l.split())) for l in lines[1:]}
            byid[n]+=len(ss)
            if n==12:
                for h in ss-spec[n]: bycut[h[3]].append(h)
                spec[n].update(ss); continue
            fresh=ss-spec[11]; spec[11].update(fresh)
            for u in fresh:
                for t in bycut[u[3]]:
                    if t[0]+u[0]>5: continue
                    if any(t[4+v]>min(u[6+v],u[8+v]) or
                           u[4+v]>min(t[6+v],t[8+v]) for v in (0,1)): continue
                    for bluexy in (0,1):
                        dx=t[1]+u[1]+bluexy-7; dy=t[2]+u[2]+bluexy-7
                        D=t[0]+u[0]+dx+dy
                        if dx<0 or dy<0 or D not in (1,3,5): continue
                        matches.add((t,u,bluexy))
            if ix%200==0:print("half job",ix,"distinct signatures",len(spec[12]),len(spec[11]),
                                "matches",len(matches),"elapsed",round(time.monotonic()-start,1),flush=True)
        print("complete",complete,"raw signature counts",dict(byid),"distinct",[(n,len(v)) for n,v in spec.items()],
              "compatible signature triples",len(matches),"digest",sha256(str(sorted(matches)).encode()).hexdigest(),
              "examples",sorted(matches)[:8],"elapsed",round(time.monotonic()-start,1),flush=True)
```
