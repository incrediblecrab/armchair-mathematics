```python
import ctypes as ct
import itertools, subprocess, tempfile, time
from pathlib import Path
from collections import Counter
import networkx as nx

codes = r"""MhcHKC?hKdHSIWTW?
MhcHG_?IIhQShWQw?
MHCh?edie]Yit_ug?
MHCh?eUhTSXwtQuc?
M@DPGUMdUs\QzO{W?
M@DPGUMcciTgya{W?
MHCIIQRhTSYhuczG?
MHCIIQRhTUYhuczG?
MHCIIQRhTJTOqKt??
MHCIIQRctIski_t??
MHCIIQRh\SXAqGt??
MHS_YI\jDeX`sswg?
MHD_gUQfDEtkr_{O_
MHCIIiRhTkXHuczG?
MHCIJURedItcqD|_?
MHCIKeQckeq[h?q??
MHCIKeQh\SXEqSt??
MHCIKeQhLSXCqSt??
MHCIKeileOycu_zO?
MHCILUilehYgu_z??
MHCILUjlehYgu_z??
MHCILUjlehYhu_z??
MHSIKQZidYUosaxG?
MHSIKukle?XBsixQ?
MHSIKukleOySt?xO?
MHSIKuijDkYQtGxO?
MHSIKuijDkYQt?xO?
MHDITUkleOyStOy??
MHDISmfidWUosatC?""".splitlines()

src = r'''
#include <algorithm>
#include <cstdint>
#include <vector>
using U=uint32_t;
#define EACH(i,m) for(U l_##i=(m);l_##i;l_##i&=l_##i-1) if(int i=__builtin_ctz(l_##i);true)
bool dfs(const U*A,int u,U av,int k){
 U t=A[u]&av;if(k==5)return t;
 EACH(i,t)if(dfs(A,i,av&~A[u],k+1))return true;
 return false;
}
extern "C" int p6(int n,const U*A){
 for(int i=0;i<n;++i)if(dfs(A,i,((1u<<n)-1)^(1u<<i),1))return 1;
 return 0;
}
extern "C" void game(int n,const U*A,int h,int k,U*out){
 U K=(1u<<h)-1,N[26],lut[4][256]={};
 for(int i=0;i<n;++i)N[i]=A[i]|(1u<<i);
 for(int b=0;b<(h+7)/8;++b)for(int s=1;s<256;++s){
  int i=8*b+__builtin_ctz(s);
  lut[b][s]=lut[b][s&(s-1)]|(i<h?(N[i]&K):0);
 }
 int size=k==3?n*n*n:n*n;
 std::vector<U> W(size),P(size),Q(size);
 for(int s=0;s<size;++s)W[s]=K&~(N[s%n]|N[s/n%n]|(k==3?N[s/n/n]:0));
 for(;;){
  for(int s=0;s<size;++s){
   U u=W[s];P[s]=lut[0][u&255]|lut[1][u>>8&255]|lut[2][u>>16&255]|lut[3][u>>24];
  }
  for(int stride=1;stride<size;stride*=n){
   for(int base=0;base<size;base+=n*stride)for(int i=0;i<n;++i)for(int t=0;t<stride;++t){
    U u=K;EACH(j,N[i]){u&=P[base+j*stride+t];if(!u)break;}
    Q[base+i*stride+t]=u;
   }
   P.swap(Q);
  }
  bool change=false;
  for(int s=0;s<size;++s){U u=W[s]&P[s];change|=u!=W[s];W[s]=u;}
  if(!change)break;
 }
 std::copy(W.begin(),W.end(),out);
}
extern "C" int singles(const U*A,U*out){
 const int h=14;U K=(1u<<h)-1,B[26];std::vector<unsigned char>ok(K+1,1);
 for(int i=0;i<h;++i){EACH(j,A[i]){EACH(k,A[j]&~(A[i]|(1u<<i))){
  EACH(l,A[k]&~(A[i]|A[j]|(1u<<j))){
   U free=K^((1u<<i)|(1u<<j)|(1u<<k)|(1u<<l));
   for(U q=free;;q=(q-1)&free){ok[q|(1u<<i)]=0;if(!q)break;}
  }
 }}}
 int cnt=0;U sat=0;
 for(int i=0;i<h;++i)if(__builtin_popcount(A[i])>=10)sat|=1u<<i;
 for(U m=1;m<=K;++m)if(ok[m]&&!(m&sat)&&__builtin_popcount(m)<=9){
  for(int i=0;i<h;++i)B[i]=A[i]|(((m>>i)&1)<<h);
  B[h]=m|(1u<<(h+1));B[h+1]=1u<<h;
  if(!p6(h+2,B))out[cnt++]=m;
 }
 return cnt;
}
'''
tmp = tempfile.TemporaryDirectory()
p = Path(tmp.name)
(p/"a.cc").write_text(src)
subprocess.run(["g++","-std=c++17","-O3","-shared","-fPIC",str(p/"a.cc"),"-o",str(p/"a.so")], check=True)
lib = ct.CDLL(str(p/"a.so"))
U = ct.c_uint32
def arr(A): return (U*len(A))(*A)
def bits(m):
    while m:
        u=m&-m;yield u.bit_length()-1;m^=u
def append(A,m): return [a|((m>>i&1)<<len(A)) for i,a in enumerate(A)]+[m]
def game(B,h,k):
    n=len(B);out=(U*(n**k))()
    lib.game(n,arr(B),h,k,out)
    return out
def starts(A,B,x,y):
    w=game(B,14,2)[x*len(B)+y]
    return sum(1<<r for r,a in enumerate(A) if (a|1<<r)&w)
def graph(A):
    G=nx.empty_graph(len(A))
    G.add_edges_from((i,j) for i,a in enumerate(A) for j in bits(a) if j<i)
    return G

def run(code):
    G=nx.from_graph6_bytes(code.encode());h=14;v=h;K=(1<<h)-1
    A=[sum(1<<j for j in G[i]) for i in range(h)]
    assert nx.is_connected(G) and not lib.p6(h,arr(A)) and all(game(A,h,2))
    assert all(a&~(b|1<<j) for i,a in enumerate(A) for j,b in enumerate(A) if i!=j)
    base=append(A,0);out=(U*(1<<h))()
    ms=out[:lib.singles(arr(A),out)]
    ss={}
    for m in ms:
        B=append(base,m|1<<v)
        r=starts(A,B,h+1,h+1)
        if r:ss[m]=r
    rows=sorted(ss,key=lambda m:(m.bit_count(),m))
    idx={m:i for i,m in enumerate(rows)}
    pair={};tally=Counter()
    for im,m in enumerate(ms):
        B=append(base,m|1<<v)
        for q in ms[im:]:
            if any(A[b].bit_count()+2>10 for b in bits(m&q)):continue
            for e in (0,1):
                if max(m.bit_count(),q.bit_count())+1+e>10:continue
                F=append(B,q|(1<<v)|(e<<(h+1)))
                if lib.p6(len(F),arr(F)):continue
                tally["feasible",e,m==q]+=1
                # If either same-vertex opening has W empty, two mobile
                # cops can walk to that vertex and then use its win.
                if m not in ss or q not in ss:continue
                r=starts(A,F,h+1,h+2)
                if r:
                    tally["live",e,m==q]+=1
                    i,j=sorted((idx[m],idx[q]))
                    pair[i,j,e]=r
    levels=Counter()
    def dfs(B,ids,s,lo):
        d=len(ids);levels[d]+=1
        if d==10:return B,s,ids
        for j in range(lo,len(rows)):
            m=rows[j];u=s&ss[m]
            if not u or any(B[b].bit_count()>=10 for b in bits(m)):continue
            options=[(0,u)]
            for a,i in enumerate(ids,h+1):
                opt=[]
                for e in (0,1):
                    r=pair.get((i,j,e),0)
                    if not r or (e and B[a].bit_count()>=10):continue
                    for mask,t in options:
                        z=mask|(e<<a)
                        if t&r and z.bit_count()+m.bit_count()+1<=10:opt.append((z,t&r))
                options=opt
                if not options:break
            for edge,t in options:
                F=append(B,m|(1<<v)|edge)
                if d>=2 and lib.p6(len(F),arr(F)):continue
                hit=dfs(F,ids+(j,),t,j)
                if hit:return hit
    hit=dfs(base,(),K,0)
    if hit:
        F,s,ids=hit;n=len(F);J=graph(F)
        assert not lib.p6(n,arr(F)) and nx.is_connected(J) and max(dict(J.degree()).values())==10
        W=game(F,n,3)
        opening=[W[(i*n+j)*n+k] for i,j,k in itertools.combinations_with_replacement(range(n),3)]
        print("COMPLETION",nx.to_graph6_bytes(J,header=False).strip().decode(),"v",v,"starts",list(bits(s)),
              "masks",[rows[i] for i in ids],"full 3-cop openings",len(opening),
              "openings with evasion",sum(map(bool,opening)),"surviving states",sum(map(int.bit_count,opening)),flush=True)
    stats=Counter(cores=1,singles=len(ms),live_singles=len(ss),live_cores=bool(ss),ten=bool(hit))
    stats.update(tally)
    print(code,"internal degree",max(map(int.bit_count,A)),"singles",len(ms),len(ss),
          "max exact depth",max(levels),"nodes at that depth",levels[max(levels)],flush=True)
    return max(map(int.bit_count,A)),stats,levels

start=time.monotonic();stats={};levels={}
for c in codes:
    d,ss,ll=run(c)
    for k in (d,"all"):
        stats.setdefault(k,Counter()).update(ss)
        levels.setdefault(k,Counter()).update(ll)
for k in (5,6,7,"all"):
    print("SUMMARY",k,dict(stats[k]),"exact assembly nodes by depth",dict(sorted(levels[k].items())),flush=True)
print("elapsed",round(time.monotonic()-start,1),flush=True)
```
