```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
from tempfile import TemporaryDirectory
from array import array
import subprocess
import numpy as np
from pysat.solvers import Solver

# Look for the closest near miss: a genuine fixed-trace joint conflict
# with as few escaping traces as possible. Separately record whether a
# conflicting trace extends to a proper core coloring; properness is
# never imposed on a neighborhood witness.
@lru_cache(None)
def disks(P,I):
    if len(P)==2:
        return ((),) if not I else ()
    u,v=P[0],P[-1]
    out=[]
    for h in range(1,len(P)-1):
        f=tuple(sorted((u,v,P[h])))
        for m in range(1<<len(I)):
            L=tuple(x for i,x in enumerate(I) if m>>i&1)
            R=tuple(x for x in I if x not in L)
            for A in disks(P[:h+1],L):
                for B in disks(P[h:],R):
                    out.append(tuple(sorted(A+B+(f,))))
    for x in I:
        for A in disks(P+(x,),tuple(y for y in I if y!=x)):
            if not any(u in g and v in g for g in A):
                out.append(tuple(sorted(A+(tuple(sorted((u,v,x))),))))
    return tuple(out)

def make(k,j,limit,file):
    meta=[]
    with file.open('w') as fout:
        for r in range(1,limit+1):
            b=k+r
            for t in range(limit-r+1):
                n=b+t
                for F in disks(tuple(range(b)),tuple(range(b,n))):
                    if t==2:
                        sw=lambda v: 2*b+1-v if v>=b else v
                        if F>tuple(sorted(tuple(sorted(map(sw,f))) for f in F)): continue
                    E={e for f in F for e in combinations(f,2)}
                    ch=sum(1<<h for h,(x,y) in enumerate(combinations(range(k),2))
                           if y>x+1 and (x,y) in E)
                    H=[i for i,f in enumerate(F) if j not in f and j+1 not in f]
                    ms=[]
                    for s in range(1<<len(H)):
                        M=tuple(h for i,h in enumerate(H) if s>>i&1)
                        if all(any(v in F[h] for h in M) for v in range(k,b)): continue
                        ms.append(sum(1<<h for h in M))
                        meta.append((b,n,F,M,ch))
                    print(n,len(F),len(ms),*(v for f in F for v in f),*ms,file=fout)
    return meta

cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <string>
#include <vector>
using namespace std;
using U=uint32_t;
int pc(U x){return __builtin_popcount(x);}
int lo(U x){return __builtin_ctz(x);}
void writeword(U x){fwrite(&x,4,1,stdout);}
struct Row{U ok=0,bad=0,mask=0;};
int main(int argc,char** argv){
 ifstream f(argv[1]);string p=argv[2];int k=p.size(),n,nf,nm;
 while(f>>n>>nf>>nm){
  vector<array<int,3>> F(nf);vector<U>N(n),M(nm);
  int a[24]={};
  for(int v=0;v<k;v++)a[v]=p[v]-'0';
  for(auto &t:F){
   for(int &v:t)f>>v;
   for(int x:t)for(int y:t)if(x!=y)N[x]|=1u<<y;
  }
  for(U &m:M)f>>m;
  vector<Row>D(1u<<(2*(n-k)));U proper=0;
  for(U q=0;q<D.size();q++){
   auto &d=D[q];
   for(int v=k;v<n;v++)a[v]=(q>>(2*(v-k)))&3;
   for(int v=0;v<n;v++){
    U z=0;for(U g=N[v];g;g&=g-1)z|=1u<<a[lo(g)];
    if(v<k)d.mask|=(pc(z)>=3?15u:z)<<(4*v);
    else if(pc(z)<min(3,pc(N[v])))d.bad|=1u<<v;
   }
   for(int h=0;h<nf;h++){
    auto t=F[h];int x=a[t[0]],y=a[t[1]],z=a[t[2]];
    if(x!=y&&x!=z&&y!=z)d.ok|=1u<<h;
   }
   if(d.ok==(1u<<nf)-1)proper=1;
  }
  vector<U>S;
  for(U m:M){
   U covered=0,cap=0;
   for(U g=m;g;g&=g-1)for(int v:F[lo(g)]){
    covered|=1u<<v;if(v<k)cap|=15u<<(4*v);
   }
   S.clear();
   for(auto &d:D)if(!(m&~d.ok)&&!(d.bad&~covered))S.push_back(d.mask|cap);
   sort(S.begin(),S.end());S.erase(unique(S.begin(),S.end()),S.end());
   sort(S.begin(),S.end(),[](U x,U y){return pc(x)>pc(y);});
   int h=0;
   for(U x:S){
    bool dom=false;for(int i=0;i<h;i++)if((x|S[i])==S[i]){dom=true;break;}
    if(!dom)S[h++]=x;
   }
   S.resize(h);sort(S.begin(),S.end());
   writeword(2*h+proper);fwrite(S.data(),4,h,stdout);
  }
 }
 return !f.eof();
}
'''

def relations(k,j,file,exe,p):
    ar=array('I'); ar.frombytes(subprocess.check_output([exe,file,''.join(map(str,p))]))
    lookup={}; tabs=[]; idx=[]; prop=[]
    pos=0
    while pos<len(ar):
        n,pr=divmod(ar[pos],2);t=tuple(ar[pos+1:pos+1+n]);pos+=n+1
        if t not in lookup: lookup[t]=len(tabs);tabs.append(t)
        idx.append(lookup[t]);prop.append(pr)
    rows=sorted({x for t in tabs for x in t}); rb={x:1<<i for i,x in enumerate(rows)}
    own=[sum(rb[x] for x in t) for t in tabs]
    allow=[]
    for v in range(k):
        masks=[0]*16
        for x,b in rb.items(): masks[(x>>(4*v))&15]|=b
        allow.append([sum(ids for b,ids in enumerate(masks) if (a|b).bit_count()>=3)
                      for a in range(16)])
    neighbors={}
    for x in rows:
        L=[allow[v][(x>>(4*v))&15] for v in range(k)]
        z=(1<<len(rows))-1
        for v in range(k):
            if v not in (j,j+1):z&=L[v]
        l=z&L[j];r=z&L[j+1]
        neighbors[x]=(l,r,l&r)
    # 1 = full witness; 2 = each target separately but not simultaneously.
    rel=np.zeros((len(tabs),len(tabs)),dtype=np.uint8)
    for i,t in enumerate(tabs):
        a=b=c=0
        for x in t:
            l,r,f=neighbors[x];a|=l;b|=r;c|=f
        rel[i]=[1 if c&u else 2 if a&u and b&u else 0 for u in own]
    assert np.array_equal(rel,rel.T)
    return np.array(idx,dtype=np.int32), np.array(prop,dtype=bool),rel

def direct(k,j,A,B,ts):
    import networkx as nx
    fresh=k;faces=[];coreedges=set()
    for b,n,F,M,_ in (A,B):
        loc=list(range(k))+list(range(fresh,fresh+n-k));fresh+=n-k
        for h,f in enumerate(F):
            x,y,z=[loc[v] for v in f]
            coreedges.update(tuple(sorted(e)) for e in combinations((x,y,z),2))
            if h in M:
                faces.extend(((x,y,fresh),(y,z,fresh),(z,x,fresh)));fresh+=1
            else: faces.append((x,y,z))
    E=Counter(tuple(sorted(e)) for f in faces for e in combinations(f,2))
    G=nx.Graph(list(E));rim=nx.Graph([e for e,d in E.items() if d==1])
    assert len({tuple(sorted(f)) for f in faces})==len(faces)
    assert set(E.values())<={1,2} and len(G)-len(E)+len(faces)==1
    assert nx.check_planarity(G)[0] and nx.is_connected(rim) and all(d==2 for _,d in rim.degree())
    for v in G:
        link=nx.Graph([tuple(x for x in f if x!=v) for f in faces if v in f])
        deg=[d for _,d in link.degree()]
        assert nx.is_connected(link) and max(deg)<=2 and deg.count(1)==(2 if v in rim else 0)
    V=lambda v,c:1+4*v+c
    flags={j:4*fresh+1,j+1:4*fresh+2}
    with Solver(name='g3') as sol,Solver(name='g3') as proper:
        for v in G:
            for s in (sol,proper):
                s.add_clause([V(v,c) for c in range(4)])
                for a,b in combinations(range(4),2):s.add_clause([-V(v,a),-V(v,b)])
            for S in combinations(range(4),min(3,G.degree(v))-1):
                sol.add_clause(([-flags[v]] if v in flags else [])+
                               [V(w,c) for w in G[v] for c in range(4) if c not in S])
        for x,y in coreedges:
            for c in range(4):proper.add_clause([-V(x,c),-V(y,c)])
        def solve(p,skip=()):
            fixed=[V(i,c) for i,c in enumerate(p)]
            if not sol.solve(assumptions=fixed+[(-f if v in skip else f) for v,f in flags.items()]):
                return None
            m=set(sol.get_model())
            a=tuple(next(c for c in range(4) if V(v,c) in m) for v in range(fresh))
            assert all(len({a[w] for w in G[v]})>=min(3,G.degree(v)) for v in G if v not in skip)
            return ''.join(map(str,a))
        full=[];gap=[]
        for p in ts:
            name=''.join(map(str,p))
            c=solve(p)
            ext=proper.solve(assumptions=[V(i,h) for i,h in enumerate(p)])
            if c is not None:full.append((name,c,ext))
            else:
                l=solve(p,(j+1,));r=solve(p,(j,))
                if l is not None and r is not None:gap.append((name,l,r,ext))
        assert bool(full)==(solve(()) is not None)
        return full,gap

def run(k,j,limit,file,exe):
    S=make(k,j,limit,file);n=len(S)
    ch=np.array([s[-1] for s in S],dtype=np.int32)
    marked=np.array([bool(s[3]) for s in S])
    legal=(ch[:,None]&ch[None,:])==0
    wins=np.zeros((n,n),dtype=np.uint8)
    flags=np.zeros_like(wins) # 1 any gap, 2 proper-extendible gap, 4 proper-extendible win
    ts=[p for p in product(range(4),repeat=k) if p[0]==0 and
        all(p[i]<=1+max(p[:i]) for i in range(1,k))]
    assert len(ts)<256
    for p in ts:
        I,pr,rel=relations(k,j,file,exe,p)
        assert len(I)==n
        for i in range(0,n,96):
            s=slice(i,i+96)
            x=rel[I[s,None],I[None,:]]
            e=pr[s,None]&pr[None,:]
            wins[s]+=x==1
            flags[s]|=(x==2).astype(np.uint8)+2*((x==2)&e).astype(np.uint8)+4*((x==1)&e).astype(np.uint8)
    print("CENSUS k,j,off,ordered legal,sides:",k,j,limit,int(legal.sum()),n,flush=True)
    no=legal&(wins==0)
    if no.any():
        for i,h in np.argwhere(np.triu(no)):
            print("EMPTY",S[i],S[h],direct(k,j,S[i],S[h],ts),flush=True)
        return
    print("legal pairs with no winning trace extendible to a proper core coloring:",
          int((legal&((flags&4)==0)).sum()),flush=True)
    chosen=None
    for label,bit,both in [('all gaps',1,False),('both marked',1,True),
                           ('proper-extendible gaps',2,False),('proper-extendible gaps, both marked',2,True)]:
        use=legal&((flags&bit)!=0)
        if both:use&=marked[:,None]&marked[None,:]
        hist=np.bincount(wins[use],minlength=len(ts)+1); occupied=np.flatnonzero(hist)
        print(label,"ordered pairs",int(hist.sum()),"five smallest (#escapes,frequency)",
              [(int(a),int(hist[a])) for a in occupied[:5]],flush=True)
        if len(occupied):
            i,h=map(int,np.argwhere(use&(wins==occupied[0]))[0])
            chosen=i,h
    if chosen:
        i,h=chosen
        full,gap=direct(k,j,S[i],S[h],ts)
        assert len(full)==wins[i,h] and bool(gap)==bool(flags[i,h]&1)
        assert any(z[-1] for z in gap)==bool(flags[i,h]&2)
        assert any(z[-1] for z in full)==bool(flags[i,h]&4)
        print("SELECTED (b,n,faces,zero-based marks,chords); identify equal seam indices:",S[i],S[h],
              "direct #wins,#gaps",len(full),len(gap),flush=True)
        print("escape traces",[(a,e) for a,c,e in full],"one coloring",full[0][1],
              "gap witnesses (trace,drop j+1,drop j,proper-extendible)",
              next((z for z in gap if z[-1]),gap[0]),flush=True)

with TemporaryDirectory(prefix="conditional_seams_") as tmp:
    w=Path(tmp);(w/'x.cc').write_text(cpp)
    subprocess.run(['g++','-O3','-std=c++17',w/'x.cc','-o',w/'x'],check=True)
    for k,j,l in [(5,1,3),(6,2,2),(6,1,2)]:
        run(k,j,l,w/'data',w/'x')
```
