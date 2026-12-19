```python
from pathlib import Path
from tempfile import TemporaryDirectory
from functools import lru_cache
from collections import Counter
from itertools import combinations, product
from array import array
from time import monotonic
import shutil, subprocess

@lru_cache(None)
def disks(P,I):
    if len(P)==2:
        return ((),) if not I else ()
    u,v=P[0],P[-1]
    result=[]
    for h in range(1,len(P)-1):
        f=tuple(sorted((u,v,P[h])))
        for m in range(1<<len(I)):
            L=tuple(x for i,x in enumerate(I) if m>>i&1)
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
    chords=[]
    with path.open("w") as file:
        for r in range(1,limit+1):
            b=k+r
            for t in range(limit-r+1):
                n=b+t
                for F in disks(tuple(range(b)),tuple(range(b,n))):
                    if t==2:
                        sw=lambda x: 2*b+1-x if x>=b else x
                        if F>tuple(sorted(tuple(sorted(map(sw,f))) for f in F)):
                            continue
                    E={e for f in F for e in combinations(f,2)}
                    ch=sum(1<<i for i,(x,y) in enumerate(combinations(range(k),2))
                           if y>x+1 and (x,y) in E)
                    H=[i for i,f in enumerate(F) if j not in f and j+1 not in f]
                    ms=[]
                    for bits in range(1<<len(H)):
                        M=tuple(h for i,h in enumerate(H) if bits>>i&1)
                        if all(any(v in F[h] for h in M) for v in range(k,b)):
                            continue
                        ms.append(sum(1<<h for h in M))
                        sides.append((b,n,F,M))
                        chords.append(ch)
                    print(n,len(F),len(ms),*(v for f in F for v in f),*ms,file=file)
    return sides,chords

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
  S.resize(h);
}
struct Row{U rainbow=0,bad=0,mask=0,tip[24]={};};
int main(int argc,char** argv){
  ifstream f(argv[1]); string p=argv[2];
  int k=p.size(),n,nf,nm;
  while(f>>n>>nf>>nm){
    vector<array<int,3>> F(nf); vector<U> N(n),M(nm),cover(nm);
    int a[24]={};
    for(int i=0;i<k;i++) a[i]=p[i]-'0';
    for(auto &s:F){for(int &v:s) f>>v; for(int x:s) for(int y:s) if(x!=y) N[x]|=1u<<y;}
    for(int i=0;i<nm;i++){
      f>>M[i]; for(U g=M[i];g;g&=g-1) for(int v:F[lo(g)]) cover[i]|=1u<<v;
    }
    vector<Row> A(1u<<(2*(n-k)));
    for(unsigned q=0;q<A.size();q++){
      auto& d=A[q];
      for(int v=k;v<n;v++) a[v]=(q>>(2*(v-k)))&3;
      for(int v=0;v<n;v++){
        U z=0;
        for(U g=N[v];g;g&=g-1) z|=1u<<a[lo(g)];
        if(v<k) d.mask|=z<<(4*v);
        else if(pc(z)<min(3,pc(N[v]))) d.bad|=1u<<v;
      }
      for(int h=0;h<nf;h++){
        auto s=F[h]; int x=a[s[0]],y=a[s[1]],z=a[s[2]];
        if(x==y||y==z||x==z) continue;
        d.rainbow|=1u<<h;
        for(int v:s) if(v<k) d.tip[h]|=1u<<(4*v+6-x-y-z);
      }
    }
    vector<U> S;
    for(int i=0;i<nm;i++){
      S.clear();
      for(auto &d:A) if(!(M[i]&~d.rainbow)&&!(d.bad&~cover[i])){
        U x=d.mask;
        for(U g=M[i];g;g&=g-1) x|=d.tip[lo(g)];
        S.push_back(x);
      }
      maximal(S);
      // A fulfilled nibble is a wildcard for joining, not an extra color witness.
      for(U &x:S) for(int v=0;v<k;v++) if(pc((x>>(4*v))&15)>=3) x|=15u<<(4*v);
      maximal(S); sort(S.begin(),S.end());
      U s=S.size(); fwrite(&s,sizeof(U),1,stdout); fwrite(S.data(),sizeof(U),s,stdout);
    }
  }
  return !f.eof();
}
'''

def types_to_bits(keys):
    L={}
    for i,x in enumerate(keys):
        L.setdefault(x,[]).append(i)
    for x,indices in L.items():
        b=bytearray((indices[-1]>>3)+1)
        for i in indices:
            b[i>>3]|=1<<(i&7)
        L[x]=int.from_bytes(b,"little")
    return L

def count(P):
    return sum(b.bit_count()*n for b,n in Counter(P).items())

def positions(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def pass_trace(k,p,P,path,exe):
    data=subprocess.check_output([exe,path,''.join(map(str,p))])
    ar=array('I'); ar.frombytes(data)
    tables=[]; i=0
    while i<len(ar):
        n=ar[i]; tables.append(tuple(ar[i+1:i+1+n]) if P[len(tables)] else ())
        i+=n+1
    assert len(tables)==len(P)
    types=types_to_bits(tables)
    rows=sorted({x for t in types for x in t})
    index={x:i for i,x in enumerate(rows)}
    allrows=(1<<len(rows))-1
    allowed=[[0]*16 for v in range(k)]
    for v in range(k):
        masks=types_to_bits([(x>>(4*v))&15 for x in rows])
        for a in range(16):
            allowed[v][a]=sum(ids for b,ids in masks.items() if (a|b).bit_count()>=3)
    compatible={}
    for x in rows:
        mask=allrows
        for v in range(k):
            mask &= allowed[v][(x>>(4*v))&15]
        compatible[x]=mask
    own={t:sum(1<<index[x] for x in t) for t in types}
    bad={}
    for t in types:
        good=0
        for x in t: good |= compatible[x]
        bad[t]=sum(bits for u,bits in types.items() if not (good&own[u]))
    cache={}
    Q=[]
    for before,t in zip(P,tables):
        key=(id(before),t)
        if key not in cache: cache[key]=before&bad[t]
        Q.append(cache[key])
    return Q,len(rows),len(types)

def check_candidate(k,j,A,B):
    from pysat.solvers import Solver
    import networkx as nx
    glued=[]; offset=k
    for b,n,F,M in (A,B):
        loc=list(range(k))+list(range(offset,offset+n-k))
        offset+=n-k
        for h,f in enumerate(F):
            x,y,z=(loc[v] for v in f)
            if h in M:
                glued.extend([(x,y,offset),(y,z,offset),(z,x,offset)])
                offset+=1
            else:
                glued.append((x,y,z))
    G=nx.Graph()
    fac=Counter()
    for f in glued:
        assert len(set(f))==3
        for x,y in combinations(f,2):
            e=tuple(sorted((x,y))); G.add_edge(*e); fac[e]+=1
    assert len({tuple(sorted(f)) for f in glued})==len(glued)
    assert set(fac.values())<={1,2} and len(G)-len(fac)+len(glued)==1
    rim=nx.Graph([e for e,m in fac.items() if m==1])
    assert nx.is_connected(rim) and all(d==2 for _,d in rim.degree())
    for v in G:
        link=nx.Graph([tuple(x for x in f if x!=v) for f in glued if v in f])
        deg=[d for _,d in link.degree()]
        assert nx.is_connected(link) and max(deg)<=2 and deg.count(1)==(2 if v in rim else 0)
    assert nx.check_planarity(G)[0] and all(G.degree(v)>=3 for v in range(k))
    print("RESIDUAL: (boundary size, core order, faces, zero-based marks); identify 0..k-1",
          k,j,A,B,flush=True)
    def solve(skip):
        V=lambda v,c:4*v+c+1
        with Solver(name='g3') as sol:
            for v in G:
                sol.add_clause([V(v,c) for c in range(4)])
                for a,b in combinations(range(4),2): sol.add_clause([-V(v,a),-V(v,b)])
                if v not in skip:
                    for S in combinations(range(4),min(3,G.degree(v))-1):
                        sol.add_clause([V(w,c) for w in G[v] for c in range(4) if c not in S])
            return sol.solve()
    print("direct SAT full, dropping j, dropping j+1:",solve(set()),solve({j}),solve({j+1}),flush=True)

def run(k,j,limit,path,exe):
    sides,C=instances(k,j,limit,path)
    by=types_to_bits(C)
    legal={a:sum(ids for b,ids in by.items() if not a&b) for a in by}
    P=[legal[a] for a in C]
    start=last=count(P)
    print("START k,j,off,sides,simple ordered pairs:",k,j,limit,len(C),start,flush=True)
    ts=[p for p in product(range(4),repeat=k) if p[0]==0
        and all(p[i]<=1+max(p[:i]) for i in range(1,k))]
    ts.sort(key=lambda p:(sum(x==y for x,y in zip(p,p[2:])),
                          sum(x==y for x,y in zip(p,p[1:])), -len(set(p)),p))
    for z,p in enumerate(ts,1):
        P,nr,nt=pass_trace(k,p,P,path,exe)
        remaining=count(P)
        if z<=3 or remaining<last or z==len(ts):
            print("TRACE",z,''.join(map(str,p)),"joint rows/types",nr,nt,
                  "unwitnessed ordered",remaining,flush=True)
        last=remaining
        if not remaining: break
    print("RESULT",k,j,limit,start,start-last,last,"traces tried",z,flush=True)
    if last:
        i=next(i for i,s in enumerate(P) if s)
        check_candidate(k,j,sides[i],sides[next(positions(P[i]))])
        return False
    return True

with TemporaryDirectory(prefix="joint_exact_") as d:
    w=Path(d); cc=shutil.which("g++") or shutil.which("clang++")
    print("compiler",cc,flush=True)
    if cc:
        (w/"t.cc").write_text(cpp)
        subprocess.run([cc,"-O3","-std=c++17",w/"t.cc","-o",w/"tab"],check=True)
        t0=monotonic()
        for k,j in [(4,1),(5,1),(6,2),(6,1)]:
            if not run(k,j,3,w/"data",w/"tab"): break
            print("elapsed",round(monotonic()-t0,1),flush=True)
```
