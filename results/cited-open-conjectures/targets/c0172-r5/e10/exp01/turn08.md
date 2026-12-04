```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
from tempfile import TemporaryDirectory
from array import array
import subprocess

# Enlarge each side away from seam vertices 1,2 by attaching a second
# partially marked disk along the ENTIRE opposite arc, not just its edges.
k,j=5,1
bases=[
    ((7,7,((0,1,6),(1,2,6),(2,3,6),(3,4,5),(3,5,6))),
     (6,7,((0,1,6),(0,5,6),(1,2,6),(2,3,6),(3,4,6),(4,5,6)))),
    ((6,6,((0,1,3),(0,3,4),(0,4,5),(1,2,3))),
     (7,7,((0,1,6),(1,2,6),(2,3,6),(3,4,6),(4,5,6))))
]

@lru_cache(None)
def disks(P,I):
    if len(P)==2: return ((),) if not I else ()
    u,v=P[0],P[-1]; out=[]
    for h in range(1,len(P)-1):
        f=tuple(sorted((u,v,P[h])))
        for s in range(1<<len(I)):
            L=tuple(x for i,x in enumerate(I) if s>>i&1)
            R=tuple(x for x in I if x not in L)
            for A in disks(P[:h+1],L):
                for B in disks(P[h:],R):
                    out.append(tuple(sorted(A+B+(f,))))
    for x in I:
        f=tuple(sorted((u,v,x)))
        for A in disks(P+(x,),tuple(y for y in I if y!=x)):
            if not any(u in g and v in g for g in A):
                out.append(tuple(sorted(A+(f,))))
    return tuple(out)

def edges(F):
    return {tuple(sorted(e)) for f in F for e in combinations(f,2)}

def cores(base):
    b,n,F=base
    arc=tuple(range(k-1,b))+(0,)
    yield n,F,tuple(range(k,b))
    h=len(arc)
    old=edges(F); shared={tuple(sorted(e)) for e in zip(arc,arc[1:])}
    for r in range(1,4):
        for t in range(4-r):
            bc=h+r
            for H in disks(tuple(range(bc)),tuple(range(bc,bc+t))):
                if t==2:
                    sw=lambda x: 2*bc+1-x if x>=bc else x
                    if H>tuple(sorted(tuple(sorted(map(sw,f))) for f in H)): continue
                loc=arc+tuple(range(n,n+r+t))
                extra=tuple(tuple(sorted(loc[v] for v in f)) for f in H)
                if old&edges(extra)!=shared: continue
                yield n+r+t,F+extra,tuple(range(n,n+r))

def make(base,file):
    meta=[]; ng=0
    with file.open("w") as out:
        for n,F,boundary in cores(base):
            ng+=1
            ch=sum(1<<i for i,(x,y) in enumerate(combinations(range(k),2))
                   if y>x+1 and (x,y) in edges(F))
            H=[i for i,f in enumerate(F) if j not in f and j+1 not in f]
            forbidden=[sum(1<<h for h in H if v in F[h]) for v in boundary]
            ms=[]
            subs=[0]
            for h in H: subs += [m|(1<<h) for m in subs]
            for m in subs:
                if all(m&f for f in forbidden): continue
                ms.append(m); meta.append((n,F,m,ch))
            print(n,len(F),len(ms),*(v for f in F for v in f),*ms,file=out)
    return meta,ng

cpp=r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdint>
#include <fstream>
#include <string>
#include <vector>
using namespace std;
using U=uint32_t;
int pc(U x){return __builtin_popcount(x);}
int lo(U x){return __builtin_ctz(x);}
struct Row{U ok=0,bad=0,seam=0;};
void maximal(vector<U>& S){
  sort(S.begin(),S.end()); S.erase(unique(S.begin(),S.end()),S.end());
  sort(S.begin(),S.end(),[](U x,U y){return pc(x)>pc(y);});
  size_t h=0;
  for(U x:S){
    bool dom=false;
    for(size_t i=0;i<h;i++) if((x|S[i])==S[i]){dom=true;break;}
    if(!dom) S[h++]=x;
  }
  S.resize(h);sort(S.begin(),S.end());
}
int main(int argc,char** argv){
  ifstream f(argv[1]);string p=argv[2];int k=p.size(),n,nf,nm;
  while(f>>n>>nf>>nm){
    vector<array<int,3>> F(nf);vector<U>N(n),M(nm);
    int a[32]={};for(int i=0;i<k;i++)a[i]=p[i]-'0';
    for(auto &t:F){
      for(int &v:t)f>>v;
      for(int x:t)for(int y:t)if(x!=y)N[x]|=1u<<y;
    }
    for(U &m:M)f>>m;
    vector<Row>D(1u<<(2*(n-k)));
    for(U q=0;q<D.size();q++){
      auto& d=D[q];
      for(int i=k;i<n;i++)a[i]=(q>>(2*(i-k)))&3;
      for(int v=0;v<n;v++){
        U z=0;for(U g=N[v];g;g&=g-1)z|=1u<<a[lo(g)];
        if(v<k)d.seam|=(pc(z)>=3?15u:z)<<(4*v);
        else if(pc(z)<min(3,pc(N[v])))d.bad|=1u<<v;
      }
      for(int h=0;h<nf;h++){
        auto t=F[h];int x=a[t[0]],y=a[t[1]],z=a[t[2]];
        if(x!=y&&y!=z&&x!=z)d.ok|=1u<<h;
      }
    }
    vector<U>S;
    for(U m:M){
      U covered=0,cap=0;
      for(U g=m;g;g&=g-1)for(int v:F[lo(g)]){
        covered|=1u<<v;
        // A rainbow marked triangle and its missing-color tip form a
        // four-colored K4. This nibble therefore has its own witness.
        if(v<k)cap|=15u<<(4*v);
      }
      S.clear();
      for(auto &d:D)if(!(m&~d.ok)&&!(d.bad&~covered))S.push_back(d.seam|cap);
      maximal(S);
      U s=S.size();fwrite(&s,sizeof(U),1,stdout);fwrite(S.data(),sizeof(U),s,stdout);
    }
  }
  return !f.eof();
}
'''
def tables(file,exe,p):
    ar=array('I'); ar.frombytes(subprocess.check_output([exe,file,''.join(map(str,p))]))
    T=[];i=0
    while i<len(ar):
        n=ar[i]; T.append(tuple(ar[i+1:i+n+1])); i+=1+n
    return T

def indexed(keys):
    d={}
    for i,x in enumerate(keys):d.setdefault(x,[]).append(i)
    for x,ids in d.items():
        b=bytearray(1+ids[-1]//8)
        for i in ids:b[i//8]|=1<<(i%8)
        d[x]=int.from_bytes(b,"little")
    return d

def responses(T,U):
    A=set(T); B=indexed(U)
    rows=sorted({y for u in B for y in u}); by={x:1<<i for i,x in enumerate(rows)}
    own={u:sum(by[y] for y in u) for u in B}
    allow=[]
    for i in range(k):
        masks=indexed([(y>>(4*i))&15 for y in rows])
        allow.append([sum(ids for b,ids in masks.items() if (a|b).bit_count()>=3)
                      for a in range(16)])
    neighbors={}
    for x in {x for t in A for x in t}:
        z=(1<<len(rows))-1
        for i in range(k):
            if i not in (j,j+1):z &= allow[i][(x>>(4*i))&15]
        l=z&allow[j][(x>>(4*j))&15];r=z&allow[j+1][(x>>(4*(j+1)))&15]
        neighbors[x]=(l,r,l&r)
    out={}
    for t in A:
        l=r=both=0
        for x in t:
            a,b,c=neighbors[x]; l|=a;r|=b;both|=c
        good=gap=0
        for u,ids in B.items():
            w=own[u]
            if both&w:good|=ids
            elif l&w and r&w:gap|=ids
        out[t]=(good,gap)
    return out

def direct(A,B):
    from pysat.solvers import Solver
    import networkx as nx
    fresh=k; faces=[]
    for n,F,m,_ in (A,B):
        loc=list(range(k))+list(range(fresh,fresh+n-k));fresh+=n-k
        for h,f in enumerate(F):
            x,y,z=[loc[v] for v in f]
            if m>>h&1:
                faces.extend(((x,y,fresh),(y,z,fresh),(z,x,fresh)));fresh+=1
            else: faces.append((x,y,z))
    E=Counter(tuple(sorted(e)) for f in faces for e in combinations(f,2))
    G=nx.Graph(list(E))
    assert set(E.values())<={1,2} and len(G)-len(E)+len(faces)==1
    assert len(set(tuple(sorted(f)) for f in faces))==len(faces)
    rim=nx.Graph([e for e,d in E.items() if d==1])
    assert nx.is_connected(rim) and all(d==2 for _,d in rim.degree())
    for v in G:
        link=nx.Graph([tuple(x for x in f if x!=v) for f in faces if v in f])
        deg=[d for _,d in link.degree()]
        assert nx.is_connected(link) and max(deg)<=2 and deg.count(1)==(2 if v in rim else 0)
    assert nx.check_planarity(G)[0] and all(G.degree(v)>=3 for v in range(k))
    V=lambda v,c:1+4*v+c
    flags={j:4*fresh+1,j+1:4*fresh+2}
    with Solver(name='g3') as sol:
        for v in G:
            sol.add_clause([V(v,c) for c in range(4)])
            for a,b in combinations(range(4),2):sol.add_clause([-V(v,a),-V(v,b)])
            for S in combinations(range(4),min(3,G.degree(v))-1):
                sol.add_clause(([-flags[v]] if v in flags else [])+
                               [V(w,c) for w in G[v] for c in range(4) if c not in S])
        def solve(p,skip=()):
            return sol.solve(assumptions=[V(v,c) for v,c in enumerate(p)]+
                             [(-f if v in skip else f) for v,f in flags.items()])
        full=[p for p in ts if solve(p)]
        gap=[p for p in ts if p not in full and solve(p,(j,)) and solve(p,(j+1,))]
        assert bool(full)==solve(())
        return len(full),len(gap),[''.join(map(str,p)) for p in full[:3]],[''.join(map(str,p)) for p in gap[:3]]

ts=[p for p in product(range(4),repeat=k) if p[0]==0 and
    all(p[i]<=1+max(p[:i]) for i in range(1,k))]
def count(P):return sum(n*b.bit_count() for b,n in Counter(P).items())

with TemporaryDirectory(prefix="opposite_arc_") as tmp:
    w=Path(tmp);(w/"x.cc").write_text(cpp)
    subprocess.run(["g++","-std=c++17","-O3",w/"x.cc","-o",w/"x"],check=True)
    for z,(left,right) in enumerate(bases,1):
        A,ca=make(left,w/"a");B,cb=make(right,w/"b")
        by=indexed([b[-1] for b in B])
        legal={a[-1]:0 for a in A}
        for c in legal:legal[c]=sum(ids for d,ids in by.items() if not c&d)
        initial=[legal[a[-1]] for a in A]
        zero=initial[:];one=[0]*len(A);gaps=[0]*len(A)
        print("BASE",z,"cap-including-absent core counts",ca,cb,"marked side counts",len(A),len(B),
              "legal cross pairs",count(initial),flush=True)
        for p in ts:
            T=tables(w/"a",w/"x",p); U=tables(w/"b",w/"x",p)
            assert len(T)==len(A) and len(U)==len(B)
            D=responses(T,U)
            for i,t in enumerate(T):
                good,gap=D[t]
                one[i]=(one[i]&~good)|(zero[i]&good)
                zero[i]&=~good;gaps[i]|=initial[i]&gap
        oneGap=[x&y for x,y in zip(one,gaps)]
        print("zero, exactly one winning trace, any fixed-trace joint conflict, both last two:",
              count(zero),count(one),count(gaps),count(oneGap),flush=True)
        select=zero if any(zero) else oneGap if any(oneGap) else gaps
        if any(select):
            i=next(i for i,s in enumerate(select) if s)
            h=(select[i]&-select[i]).bit_length()-1
            print("selected (n,F,mark bitmask,chords), seam 0..4:",A[i],B[h],flush=True)
            print("direct full/gap counts and first traces:",direct(A[i],B[h]),flush=True)
```
