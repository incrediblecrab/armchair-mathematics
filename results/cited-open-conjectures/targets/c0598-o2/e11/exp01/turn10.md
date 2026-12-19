```python
import ctypes as ct
import subprocess, tempfile, time
from pathlib import Path
from collections import Counter
import networkx as nx

codes = r"""MHCh?edie]Yit_ug?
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
MHCIJURedItcqD|_?""".splitlines()

src=r'''
#include <algorithm>
#include <cstdint>
#include <vector>
using U=uint32_t;
#define EACH(i,m) for(U l_##i=(m);l_##i;l_##i&=l_##i-1) if(int i=__builtin_ctz(l_##i);true)
bool dfs(const U*A,int i,U av,int k){
 U t=A[i]&av;if(k==5)return t;
 EACH(j,t)if(dfs(A,j,av&~A[i],k+1))return true;return false;
}
extern "C" int p6(int n,const U*A){
 for(int i=0;i<n;++i)if(dfs(A,i,((1u<<n)-1)^(1u<<i),1))return 1;
 return 0;
}
extern "C" U game(int n,const U*A,int h,int k,int goal){
 U K=(1u<<h)-1,N[26],lut[4][256]={};
 for(int i=0;i<n;++i)N[i]=A[i]|(1u<<i);
 for(int b=0;b<(h+7)/8;++b)for(int s=1;s<256;++s){
  int i=8*b+__builtin_ctz(s);
  lut[b][s]=lut[b][s&(s-1)]|(i<h?(N[i]&K):0);
 }
 int size=k==3?n*n*n:n*n;
 std::vector<U> W(size),P(size),Q(size);
 for(int s=0;s<size;++s)W[s]=K&~(N[s%n]|N[s/n%n]|(k==3?N[s/n/n]:0));
 while(W[goal]){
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
 return W[goal];
}
extern "C" int masks(int h,const U*A,U*out){
 U K=(1u<<h)-1,B[26];std::vector<unsigned char>ok(K+1,1);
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
tmp=tempfile.TemporaryDirectory()
p=Path(tmp.name)
(p/"a.cc").write_text(src)
subprocess.run(["g++","-std=c++17","-O3","-shared","-fPIC",str(p/"a.cc"),"-o",str(p/"a.so")],check=True)
lib=ct.CDLL(str(p/"a.so"))
U=ct.c_uint32
lib.game.restype=U
def arr(A):return (U*len(A))(*A)
def append(A,m):return [a|((m>>i&1)<<len(A)) for i,a in enumerate(A)]+[m]
def bits(m):
    while m:
        u=m&-m;yield u.bit_length()-1;m^=u
def starts(A,B,x,y):
    w=lib.game(len(B),arr(B),14,2,x*len(B)+y)
    return sum(1<<r for r,a in enumerate(A) if (a|1<<r)&w)
def run(code):
    G=nx.from_graph6_bytes(code.encode());h=14;v=h;K=(1<<h)-1
    A=[sum(1<<j for j in G[i]) for i in range(h)]
    assert not lib.p6(h,arr(A)) and lib.game(h,arr(A),h,2,0)
    base=append(A,0);out=(U*(1<<h))()
    ms=out[:lib.masks(h,arr(A),out)]
    ss={}
    for m in ms:
        B=append(base,m|1<<v)
        r=starts(A,B,h+1,h+1)
        if r:ss[m]=r
    rows=sorted(ss,key=lambda m:(m.bit_count(),m))
    pair={};tally=Counter()
    for i,m in enumerate(rows):
        B=append(base,m|1<<v)
        for j in range(i,len(rows)):
            q=rows[j]
            if any(A[b].bit_count()+2>10 for b in bits(m&q)):continue
            for e in (0,1):
                if max(m.bit_count(),q.bit_count())+1+e>10:continue
                F=append(B,q|(1<<v)|(e<<(h+1)))
                if lib.p6(len(F),arr(F)):continue
                tally["feasible",e,i==j]+=1
                r=starts(A,F,h+1,h+2)
                if r:
                    tally["live",e,i==j]+=1
                    pair[i,j,e]=r
    levels=Counter()
    # Relaxation retains the common start and all H degree capacities
    # but lets each pair choose its edge status independently.
    def relaxed(ids,s,cap,lo):
        levels[len(ids)]+=1
        if len(ids)==10:return True
        for j in range(lo,len(rows)):
            m=rows[j];t=s&ss[m]
            if not t or any(cap[b]==0 for b in bits(m)):continue
            for i in ids:t&=pair.get((i,j,0),0)|pair.get((i,j,1),0)
            if t:
                c=cap.copy()
                for b in bits(m):c[b]-=1
                if relaxed(ids+(j,),t,c,j):return True
        return False
    ok=relaxed((),K,[10-a.bit_count() for a in A],0)
    print(code,"single",len(ms),len(rows),"pairs",dict(tally),"relaxed depths",dict(sorted(levels.items())),
          "ten",ok,flush=True)
    if not ok:return
    exact=Counter()
    def dfs(B,ids,s,lo):
        exact[len(ids)]+=1
        if len(ids)==10:return B,s,ids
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
                if len(ids)>=2 and lib.p6(len(F),arr(F)):continue
                hit=dfs(F,ids+(j,),t,j)
                if hit:return hit
    hit=dfs(base,(),K,0)
    print("exact",dict(sorted(exact.items())),"ten",bool(hit),flush=True)
    if hit:
        F,s,ids=hit;n=len(F)
        J=nx.empty_graph(n)
        J.add_edges_from((i,j) for i,a in enumerate(F) for j in bits(a) if j<i)
        assert not lib.p6(n,arr(F)) and nx.is_connected(J) and max(dict(J.degree()).values())==10
        print("COMPLETION",nx.to_graph6_bytes(J,header=False).strip().decode(),"v",v,"starts",list(bits(s)),
              "masks",[rows[i] for i in ids],"full evasion bitsets from stacked v with 2 and 3 cops",
              [lib.game(n,arr(F),n,k,v*sum(n**i for i in range(k))) for k in (2,3)],flush=True)
for code in codes:run(code)
```
