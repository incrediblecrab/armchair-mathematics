```python
from functools import lru_cache
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from tempfile import TemporaryDirectory
from array import array
from time import monotonic
import subprocess

@lru_cache(None)
def disks(P,I):
    if len(P)==2:
        return ((),) if not I else ()
    u,v=P[0],P[-1]
    result=[]
    for h in range(1,len(P)-1):
        f=tuple(sorted((u,v,P[h])))
        for s in range(1<<len(I)):
            L=tuple(x for i,x in enumerate(I) if s>>i&1)
            R=tuple(x for x in I if x not in L)
            for A in disks(P[:h+1],L):
                for B in disks(P[h:],R):
                    result.append(tuple(sorted(A+B+(f,))))
    for x in I:
        f=tuple(sorted((u,v,x)))
        for A in disks(P+(x,),tuple(y for y in I if y!=x)):
            if not any(u in g and v in g for g in A):
                result.append(tuple(sorted(A+(f,))))
    return tuple(result)

def instances(k,j,limit,path):
    sides=[]
    with path.open('w') as fout:
        for r in range(1,limit+1):
            b=k+r
            for t in range(limit-r+1):
                n=b+t
                for F in disks(tuple(range(b)),tuple(range(b,n))):
                    if t==2:
                        sw=lambda x: 2*b+1-x if x>=b else x
                        if F>tuple(sorted(tuple(sorted(map(sw,f))) for f in F)): continue
                    E={e for f in F for e in combinations(f,2)}
                    ch=sum(1<<i for i,(x,y) in enumerate(combinations(range(k),2))
                           if y>x+1 and (x,y) in E)
                    H=[i for i,f in enumerate(F) if j not in f and j+1 not in f]
                    ms=[]
                    for s in range(1<<len(H)):
                        M=tuple(h for i,h in enumerate(H) if s>>i&1)
                        if all(any(v in F[h] for h in M) for v in range(k,b)): continue
                        ms.append(sum(1<<h for h in M))
                        for U in range(1<<(r+1)):
                            sides.append((b,n,F,M,U,ch))
                    print(b,n,len(F),len(ms),*(v for f in F for v in f),*ms,file=fout)
    return sides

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
void maximal(vector<U>& S){
  sort(S.begin(),S.end()); S.erase(unique(S.begin(),S.end()),S.end());
  sort(S.begin(),S.end(),[](U x,U y){return pc(x)>pc(y);});
  size_t h=0;
  for(U x:S){
    bool dom=false;
    for(size_t i=0;i<h;i++) if((x|S[i])==S[i]){dom=true;break;}
    if(!dom) S[h++]=x;
  }
  S.resize(h); sort(S.begin(),S.end());
}
struct Enumerator{
  int k,b,n,nf,nm,R;
  vector<array<int,3>> F;
  vector<U> N,M,rows[16];
  int a[24]={};
  U mask[24]={},deg[24]={},req[24]={};
  void ears(int i,U Uset){
    if(i==R){
      for(int v=k;v<n;v++) if(pc(mask[v])<int(req[v])) return;
      U x=0;
      for(int v=0;v<k;v++)
        x|=(pc(mask[v])>=3?15u:mask[v])<<(4*v);
      rows[Uset].push_back(x);
      return;
    }
    ears(i+1,Uset);
    int v=k-1+i,w=(v+1)%b;
    if(a[v]==a[w])return; // degree-two ear must see unequal ends
    U mv=mask[v],mw=mask[w],dv=req[v],dw=req[w];
    req[v]=req[w]=3; // each endpoint already had at least two neighbors
    for(int c=0;c<4;c++){
      mask[v]=mv|(1u<<c); mask[w]=mw|(1u<<c);
      ears(i+1,Uset|(1u<<i));
    }
    mask[v]=mv;mask[w]=mw;req[v]=dv;req[w]=dw;
  }
  void process(){
    R=b-k+1;
    for(auto m:M){
      for(int i=0;i<(1<<R);i++)rows[i].clear();
      for(U q=0;q<(1u<<(2*(n-k)));q++){
        for(int v=k;v<n;v++) a[v]=(q>>(2*(v-k)))&3;
        for(int v=0;v<n;v++){
          U z=0;
          for(U h=N[v];h;h&=h-1) z|=1u<<a[lo(h)];
          mask[v]=z; deg[v]=pc(N[v]);
        }
        bool ok=true;
        for(U g=m;g;g&=g-1){
          auto t=F[lo(g)]; int x=a[t[0]],y=a[t[1]],z=a[t[2]];
          if(x==y||x==z||y==z){ok=false;break;}
          for(int v:t){mask[v]|=1u<<(6-x-y-z);deg[v]++;}
        }
        if(!ok)continue;
        for(int v=0;v<n;v++) req[v]=min(3u,deg[v]);
        for(int v=b;v<n;v++) if(pc(mask[v])<int(req[v]))ok=false;
        if(ok) ears(0,0);
      }
      for(int i=0;i<(1<<R);i++){
        auto &S=rows[i]; maximal(S);
        U s=S.size(); fwrite(&s,sizeof(U),1,stdout); fwrite(S.data(),sizeof(U),s,stdout);
      }
    }
  }
};
int main(int argc,char** argv){
  ifstream f(argv[1]); string p=argv[2]; Enumerator e; e.k=p.size();
  for(int i=0;i<e.k;i++)e.a[i]=p[i]-'0';
  while(f>>e.b>>e.n>>e.nf>>e.nm){
    e.F.resize(e.nf); e.M.resize(e.nm); e.N.assign(e.n,0);
    for(auto &t:e.F){
      for(int &v:t)f>>v;
      for(int x:t) for(int y:t)if(x!=y)e.N[x]|=1u<<y;
    }
    for(U &m:e.M)f>>m;
    e.process();
  }
  return !f.eof();
}
'''

def indexed(keys):
    d={}
    for i,x in enumerate(keys): d.setdefault(x,[]).append(i)
    for x,L in d.items():
        b=bytearray(1+(L[-1]>>3))
        for i in L: b[i>>3]|=1<<(i&7)
        d[x]=int.from_bytes(b,'little')
    return d

def traces(k):
    ts=[p for p in product(range(4),repeat=k) if p[0]==0 and
        all(p[i]<=1+max(p[:i]) for i in range(1,k))]
    return sorted(ts,key=lambda p:(sum(x==y for x,y in zip(p,p[2:])),
                                   sum(x==y for x,y in zip(p,p[1:])), -len(set(p)),p))

def count(P):
    return sum(x.bit_count()*n for x,n in Counter(P).items())

def step(k,p,P,file,exe):
    ar=array('I')
    ar.frombytes(subprocess.check_output([exe,file,''.join(map(str,p))]))
    T=[]; i=0
    while i<len(ar):
        n=ar[i]; T.append(tuple(ar[i+1:i+1+n]) if P[len(T)] else ()); i+=1+n
    assert len(T)==len(P)
    types=indexed(T)
    rows=sorted({x for t in types for x in t})
    ii={x:1<<i for i,x in enumerate(rows)}
    own={t:sum(ii[x] for x in t) for t in types}
    allow=[]
    for v in range(k):
        masks=indexed([(x>>(4*v))&15 for x in rows])
        allow.append([sum(ids for b,ids in masks.items() if (a|b).bit_count()>=3)
                      for a in range(16)])
    neighbors={}
    for x in rows:
        mask=(1<<len(rows))-1
        for v in range(k): mask &= allow[v][(x>>(4*v))&15]
        neighbors[x]=mask
    bad={}
    for t in types:
        good=0
        for x in t: good |= neighbors[x]
        bad[t]=sum(bits for u,bits in types.items() if not (good&own[u]))
    cache={}
    Q=[]
    for before,t in zip(P,T):
        key=(id(before),t)
        if key not in cache: cache[key]=before&bad[t]
        Q.append(cache[key])
    return Q

def direct(k,j,A,B):
    from pysat.solvers import Solver
    import networkx as nx
    fresh=k; faces=[]
    for b,n,F,M,U,_ in (A,B):
        loc=list(range(k))+list(range(fresh,fresh+n-k)); fresh+=n-k
        for h,f in enumerate(F):
            x,y,z=[loc[v] for v in f]
            if h in M:
                faces.extend(((x,y,fresh),(y,z,fresh),(z,x,fresh))); fresh+=1
            else:
                faces.append((x,y,z))
        for i in range(b-k+1):
            if U>>i&1:
                v=k-1+i
                faces.append((loc[v],loc[(v+1)%b],fresh)); fresh+=1
    E=Counter(tuple(sorted(e)) for f in faces for e in combinations(f,2))
    G=nx.Graph(list(E))
    assert len({tuple(sorted(f)) for f in faces})==len(faces)
    assert nx.check_planarity(G)[0] and set(E.values())<={1,2}
    assert len(G)-len(E)+len(faces)==1 and nx.is_connected(G)
    rim=nx.Graph([e for e,x in E.items() if x==1])
    assert nx.is_connected(rim) and all(d==2 for _,d in rim.degree())
    for v in G:
        link=nx.Graph([tuple(x for x in f if x!=v) for f in faces if v in f])
        deg=[d for _,d in link.degree()]
        assert nx.is_connected(link) and max(deg)<=2 and deg.count(1)==(2 if v in rim else 0)
    V=lambda v,c: 1+4*v+c
    flags={j:4*fresh+1,j+1:4*fresh+2}
    with Solver(name='g3') as sol:
        for v in G:
            sol.add_clause([V(v,c) for c in range(4)])
            for a,b in combinations(range(4),2):
                sol.add_clause([-V(v,a),-V(v,b)])
            for S in combinations(range(4),min(3,G.degree(v))-1):
                sol.add_clause(([-flags[v]] if v in flags else [])+
                               [V(w,c) for w in G[v] for c in range(4) if c not in S])
        def solve(p,skip=()):
            assumptions=[V(i,c) for i,c in enumerate(p)]
            assumptions += [(-f if v in skip else f) for v,f in flags.items()]
            if not sol.solve(assumptions=assumptions): return False
            m=set(sol.get_model())
            a={v:next(c for c in range(4) if V(v,c) in m) for v in G}
            assert all(len({a[w] for w in G[v]})>=min(3,G.degree(v)) for v in G if v not in skip)
            return True
        t=traces(k)
        full=[p for p in t if solve(p)]
        gap=[p for p in t if p not in full and solve(p,(j,)) and solve(p,(j+1,))]
        return full,gap

def run(k,j,limit,file,exe):
    A=instances(k,j,limit,file)
    C=[a[-1] for a in A]; by=indexed(C)
    legal={a:sum(ids for b,ids in by.items() if not a&b) for a in by}
    P=[legal[a] for a in C]
    start=count(P)
    print("EXTENDED start k,j,off,sides,ordered simple pairs",k,j,limit,len(A),start,flush=True)
    for z,p in enumerate(traces(k),1):
        P=step(k,p,P,file,exe)
        rem=count(P)
        if z in (1,9,43,100,177) or not rem:
            print("traces tried, remaining",z,rem,flush=True)
        if not rem: break
    print("RESULT k,j,off,witnessed,unwitnessed",k,j,limit,start-rem,rem,flush=True)
    if rem:
        i=next(i for i,x in enumerate(P) if x)
        h=(P[i]&-P[i]).bit_length()-1
        print("RESIDUAL sides b,n,F,M,rim-ear mask,chords",A[i],A[h],
              "direct (good,gap) traces",direct(k,j,A[i],A[h]),flush=True)
    return not rem

A=(6,6,((0,1,3),(0,3,4),(0,4,5),(1,2,3)),(1,))
B=(7,7,((0,1,6),(1,2,6),(2,3,6),(3,4,6),(4,5,6)),(3,))
hist=Counter()
for u,v in product(range(4),range(8)):
    full,gap=direct(5,1,A+(u,0),B+(v,0))
    hist[len(full),len(gap)]+=1
print("SAT: 32 attachment supports on fixed conditional conflict; "
      "(full traces,gap traces):multiplicity",sorted(hist.items()),flush=True)
with TemporaryDirectory(prefix="joint_rim_") as d:
    w=Path(d); (w/'x.cc').write_text(cpp)
    subprocess.run(['g++','-O3','-std=c++17',w/'x.cc','-o',w/'tab'],check=True)
    t0=monotonic()
    for k,j,l in [(4,1,3),(5,1,2),(6,2,2),(6,1,2)]:
        if not run(k,j,l,w/'data',w/'tab'): break
        print("elapsed",round(monotonic()-t0,1),flush=True)
```
