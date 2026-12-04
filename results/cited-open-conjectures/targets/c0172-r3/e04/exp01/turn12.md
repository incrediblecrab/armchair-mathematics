```python
from array import array
from functools import cache
from itertools import permutations, product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, time
import numpy as np

def E(i,j):
    if i>j: i,j=j,i
    return 1<<(j*(j-1)//2+i)

def translate(gs,I):
    if I==list(range(len(I))): return gs
    bits=[E(I[i],I[j]) for j in range(len(I)) for i in range(j)]
    ts=[]
    for k in range(0,len(bits),8):
        t=[0]
        for b in bits[k:k+8]: t += [v|b for v in t]
        ts.append(t)
    out=array('Q')
    for g in gs:
        v=0
        for t in ts: v|=t[g&255]; g>>=8
        out.append(v)
    return out

@cache
def disks(n,p):
    if p==2: return (1,) if n==2 else ()
    root=E(0,p-1)
    out=array('Q')
    if n>p: out.extend(g|root for g in disks(n,p+1) if not g&root)
    for t in range(1,p-1):
        for j in range(n-p+1):
            A,B=disks(t+1+j,t+1),disks(n-t-j,p-t)
            if A and B:
                L=translate(A,[*range(t+1),*range(p,p+j)])
                R=translate(B,[*range(t,p),*range(p+j,n)])
                for a in L: out.extend((a|root)|b for b in R)
    return out

P=[(0,*s) for s in permutations((1,2,3))]
cap=np.array([i if i.bit_count()<3 else 15 for i in range(16)],dtype='u1')
pop=np.array([i.bit_count() for i in range(16)],dtype='u1')
def levels(b):
    return [b]+([b|1<<c for c in range(4) if not b>>c&1] if b.bit_count()==1 else [])+[15]
def dimensions(p):
    b,a,x,A,B=p
    return [levels(m) for m in (1<<a,(1<<b)|1,(1<<a)|(1<<A),1|(1<<B),1<<A)]
def order(g):
    return next(n for n in range(2,12) if n*(n-1)//2>=g.bit_length())
@cache
def direct(g,p):
    n=order(g)
    adj=[[j for j in range(n) if i!=j and g&E(i,j)] for i in range(n)]
    N=4**(n-5)
    C=np.empty((n,N),dtype='u1')
    C[:5]=np.array(p,dtype='u1')[:,None]
    for i in range(5,n): C[i]=(np.arange(N)>>(2*(i-5)))&3
    M=np.stack([np.bitwise_or.reduce(1<<C[ns],axis=0) for ns in adj])
    ok=np.all(pop[M[5:]]>=np.array([min(3,len(ns)) for ns in adj[5:]])[:,None],axis=0)
    return np.unique(cap[M[:5,ok].T],axis=0)

# Compute the three critical two-sector compatibility predicates independently:
# outermost spokes rainbow, middle spoke unrestricted, hub still open.
v,w=80869925,3059844445733
crit=[(v,v),(w,v),(v,w)]
allow=np.zeros((6,1<<20),dtype='u1')
for gi,(_,A,B,_) in enumerate(P):
    outer=(2,1,0,A,B)
    single=np.array(list(product(*dimensions(outer))),dtype='u1')
    ix=(single.astype('i4')<<(4*np.arange(5))).sum(axis=1)
    for k,(g,h) in enumerate(crit):
        rows=[]
        for a,b in product(range(4),repeat=2):
            l=direct(g,(2,1,0,a,b))
            r=direct(h,(B,A,0,a,b))
            i,j=np.where(np.all(cap[l[:,None,3:]|r[None,:,3:]]==15,axis=2))
            if len(i):
                rows.append(np.column_stack((l[i,0],l[i,1],cap[l[i,2]|r[j,2]],r[j,1],r[j,0])))
        duo=np.unique(np.concatenate(rows),axis=0)
        possible=np.zeros(len(single),dtype=bool)
        for t in duo:
            possible|=np.all(cap[single|t]==15,axis=1)
        allow[gi,ix[possible]]|=1<<k

patterns=[]
for b,a in [(2,1),(1,1),(0,1),(1,0),(0,0)]:
    stab=[p for p in P if (p[b],p[a])==(b,a)]
    for A,B in product(range(4),repeat=2):
        if (A,B)==min((p[A],p[B]) for p in stab):
            patterns.append((b,a,0,A,B))
assert len(patterns)==51

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using W=uint64_t;
int pc[16],cap[16];unsigned char om[4096][64],allow[6][1<<20];
struct Pat {int p[5],size[5],idx[5][16],val[5][5],stride[5],length;};
vector<Pat> pats;
Pat make(int b,int a,int A,int B){
 Pat t={{b,a,0,A,B}};
 int base[]={1<<a,1|1<<b,(1<<a)|(1<<A),1|1<<B,1<<A};
 t.length=1;
 for(int i=4;i>=0;i--){
  int s=0,z=base[i];auto add=[&](int m){t.idx[i][m]=s;t.val[i][s++]=m;};
  add(z);if(pc[z]==1)for(int c=0;c<4;c++)if(!(z>>c&1))add(z|1<<c);add(15);
  t.size[i]=s;t.stride[i]=t.length;t.length*=s;
 }return t;
}
struct Graph{
 int n,local[11]={},outer[11]={},deg[11]={};
 Graph(W code){
  n=2;while(n*(n-1)/2<64-__builtin_clzll(code))n++;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++)if(code>>(j*(j-1)/2+i)&1){
   local[i]|=1<<j;local[j]|=1<<i;deg[i]++;deg[j]++;
  }
  for(int i=0;i<n;i++){outer[i]=local[i]&31;local[i]>>=5;}
 }
 template<class F> void visit(const Pat&t,F fun){
  int bm[32]={},b[11];for(int s=1;s<32;s++)bm[s]=bm[s&(s-1)]|1<<t.p[__builtin_ctz(s)];
  for(int i=0;i<n;i++)b[i]=bm[outer[i]];
  for(int j=0;j<1<<(2*(n-5));j++){
   bool ok=true;auto &m=om[j];for(int i=5;i<n;i++)if(pc[b[i]|m[local[i]]]<min(3,deg[i])){ok=false;break;}
   if(!ok)continue;
   int z[5];for(int i=0;i<5;i++)z[i]=cap[b[i]|m[local[i]]];
   if(fun(z))return;
  }
 }
};
int main(){
 for(int i=0;i<16;i++){pc[i]=__builtin_popcount(i);cap[i]=pc[i]>=3?15:i;}
 FILE*f=fopen("allow","rb");assert(fread(allow,1,sizeof(allow),f)==sizeof(allow));fclose(f);
 f=fopen("p","r");int b,a,x,A,B;while(fscanf(f,"%d%d%d%d%d",&b,&a,&x,&A,&B)==5)pats.push_back(make(b,a,A,B));
 fclose(f);assert(pats.size()==51);
 for(int j=0;j<4096;j++)for(int s=1;s<64;s++)om[j][s]=om[j][s&(s-1)]|1<<((j>>(2*__builtin_ctz(s)))&3);
 vector<Pat> r;for(int a=1;a<4;a++)for(int b=1;b<4;b++)if(a!=b)r.push_back(make(2,1,a,b));
 f=fopen("all","rb");FILE*out=fopen("remain","wb");W code;
 int hist[8]={};
 while(fread(&code,8,1,f)){
  Graph G(code);int have=0;
  for(int i=0;i<6&&have!=7;i++)G.visit(r[i],[&](int*z){
   have|=allow[i][z[0]|z[1]<<4|z[2]<<8|z[3]<<12|z[4]<<16];return have==7;
  });
  hist[7^have]++;
  if(have==7)continue;
  fwrite(&code,8,1,out);
  array<W,497>row={};int offset=0;
  for(auto&t:pats){
   vector<unsigned char> u(t.length);
   G.visit(t,[&](int*z){int key=0;for(int i=0;i<5;i++)key+=t.stride[i]*t.idx[i][z[i]];
    u[key]=1;return false;});
   for(int i=0;i<5;i++)for(int j=t.length-1;j>=0;j--)if(u[j]){
    int s=j/t.stride[i]%t.size[i];
    for(int q=0;q<s;q++)if(!(t.val[i][q]&~t.val[i][s]))u[j-(s-q)*t.stride[i]]=1;
   }
   for(int j=0;j<t.length;j++)if(u[j])row[(offset+j)/64]|=W(1)<<((offset+j)%64);
   offset+=t.length;
  }
  assert(offset==31800);fwrite(row.data(),8,row.size(),out);
 }fclose(f);fclose(out);
 printf("counts by missed-critical mask:");for(int f:hist)printf(" %d",f);puts("");
}
'''
with TemporaryDirectory() as td:
    d=Path(td)
    bad=sum(E(i,j) for j in range(5) for i in range(j-1))
    with (d/'all').open('wb') as f:
        for n in range(6,12):
            for p in range(6,n+1): array('Q',(g for g in disks(n,p) if not g&bad)).tofile(f)
    allow.tofile(d/'allow')
    (d/'p').write_text(''.join(' '.join(map(str,p))+'\n' for p in patterns))
    (d/'q.cpp').write_text(src)
    subprocess.run(['g++','-std=c++17','-O3','q.cpp','-o','q'],cwd=d,check=True)
    subprocess.run(['./q'],cwd=d,check=True)
    data=(d/'remain').read_bytes()
    length=8+497*8
    assert len(data)==424*length
    reps={}
    for i in range(0,len(data),length):
        g=int.from_bytes(data[i:i+8],'little')
        r=int.from_bytes(data[i+8:i+length],'little')
        reps.setdefault(r,g)
    minimal=[]
    for r in sorted(reps,key=int.bit_count):
        if not any(r&t==t for t in minimal): minimal.append(r)
    print("424 residual sectors: distinct unrestricted tables",len(reps),"minimal",len(minimal))
    print("minimal residual sector codes:",[reps[r] for r in minimal])
    print("minimal residual table weights:",[r.bit_count() for r in minimal])
    print("ordered residual triples after dominance reduction:",len(minimal)**3)
```
