```python
from itertools import permutations, product, combinations_with_replacement
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil
import numpy as np

G = [p for p in permutations(range(4)) if not sum(p[a]>p[b] for a in range(4) for b in range(a+1,4))%2]
mul = [[G.index(tuple(g[h[i]] for i in range(4))) for h in G] for g in G]
inv = [p.index(0) for p in mul]
s,t = G.index((1,0,3,2)),G.index((1,2,0,3))
H = [[0],[0,s],[0,t,mul[t][t]],[0,s]]
n = len(H)
rep,act = [],[]
for h in H:
    C = sorted({frozenset(mul[g][k] for k in h) for g in range(12)},key=min)
    rep.append(list(map(min,C)))
    act.append([[C.index(frozenset(mul[g][k] for k in c)) for c in C] for g in range(12)])
def bits(S): return sum(1<<j for j in set(S))
def elems(m):
    while m:
        u=m&-m
        yield u.bit_length()-1
        m-=u
def shift(m,p): return bits(p[j] for j in elems(m))
pairs=list(combinations_with_replacement(range(n),2))
block=lambda i,j: pairs.index(tuple(sorted((i,j))))
O={}; groups=[]; weights=[]
for i,j in pairs:
    A=sorted({bits(act[j][g][x] for g in H[i]) for x in range(len(rep[j]))})
    ab=[(a,bits(x for x,g in enumerate(rep[i]) if a>>act[j][inv[g]][0]&1)) for a in A]
    if i==j: ab=[(a,b) for a,b in ab if a<b]
    oo=[]
    for z in product(range(3),repeat=len(ab)):
        f=sum(a for (a,b),c in zip(ab,z) if c==1)
        r=sum(b for (a,b),c in zip(ab,z) if c==2)
        oo.append((f|r,f|r) if i==j else (f,r))
    O[i,j]=np.array([a for a,b in oo]); O[j,i]=np.array([b for a,b in oo])
    keys=[(a.bit_count(),b.bit_count()) for a,b in oo]
    gs=[[u for u,k in enumerate(keys) if k==v] for v in sorted(set(keys))]
    groups.append(gs); weights.append(list(map(len,gs)))
print("blocks (states, profiles)", [(len(O[p]),len(gs)) for p,gs in zip(pairs,groups)],flush=True)
D={ij:np.unique(a) for ij,a in O.items()}
index={ij:np.searchsorted(D[ij],a) for ij,a in O.items()}
pop=np.array([i.bit_count() for i in range(4096)],dtype=np.int8)
def squeeze(z,axis,gs):
    return np.stack([np.take(z,g,axis=axis).max(axis=axis) for g in gs],axis=axis)

# Local upper bounds: maximize 2|Fij|-|Fij ∪ Fik Fkj| over assignments
# with the specified three block profiles, respecting repeated blocks.
tbl={}
for i,j,k in product(range(n),repeat=3):
    inc=[(i,j),(i,k),(k,j)]
    ids=[block(*p) for p in inc]
    dims=sorted(set(ids))
    a,b,c=(D[p] for p in inc)
    step=np.zeros((len(b),len(c)),dtype=np.uint16)
    for x,f in enumerate(b):
        for y,g in enumerate(c):
            for e in elems(int(f)):
                step[x,y]|=shift(int(g),act[j][rep[k][e]])
    q=2*pop[a,None,None]-pop[a[:,None,None]|step[None,:,:]]
    if len(dims)==3:
        for axis,(p,d) in enumerate(zip(inc,ids)):
            q=squeeze(q,axis,[np.unique(index[p][g]) for g in groups[d]])
        q=q.transpose(tuple(ids.index(d) for d in dims))
    else:
        ix=np.ix_(*(np.arange(len(O[pairs[d]])) for d in dims))
        q=q[tuple(index[p][ix[dims.index(d)]] for p,d in zip(inc,ids))]
        for axis,d in enumerate(dims): q=squeeze(q,axis,groups[d])
    tbl[i,j,k]=dims,q

src=['#include <cstdio>\n#include <algorithm>\nusing namespace std;']
def arr(name,a,typ='signed char'):
    src.append(f'static const {typ} {name}[]={{'+','.join(map(str,np.ravel(a)))+'};')
for d,ws in enumerate(weights): arr(f'w{d}',ws,'int')
src.append(r'''
static int feasible(const int a[4][4]){
  for(int i=0;i<4;i++) if(*max_element(a[i],a[i]+4)<=0) return 0;
  // Enumerate extreme rays by support and active quotient columns.
  for(int i=0;i<4;i++) for(int j=0;j<i;j++){
    int lo=0,ld=1,hi=1,hd=0;
    bool ok=true;
    for(int k=0;k<4;k++){
      int p=a[i][k],q=a[j][k];
      if(q>0){if(p>=0){ok=false;break;} if(!hd || -p*hd<hi*q){hi=-p;hd=q;}}
      if(q==0 && p>0){ok=false;break;}
      if(q<0 && p*ld>lo*(-q)){lo=p;ld=-q;}
    }
    if(ok && (!hd || lo*hd<=hi*ld)) return 0;
  }
  for(int omitted=0;omitted<4;omitted++){
    int u=(omitted+1)%4,v=(omitted+2)%4,w=(omitted+3)%4;
    for(int j=0;j<4;j++) for(int k=0;k<j;k++){
      int x=a[v][j]*a[w][k]-a[w][j]*a[v][k];
      int y=a[w][j]*a[u][k]-a[u][j]*a[w][k];
      int z=a[u][j]*a[v][k]-a[v][j]*a[u][k];
      if(x<0){x=-x;y=-y;z=-z;}
      if(x<=0 || y<=0 || z<=0) continue;
      bool ok=true;
      for(int l=0;l<4;l++) if(x*a[u][l]+y*a[v][l]+z*a[w][l]>0) ok=false;
      if(ok) return 0;
    }
  }
  for(int omit=0;omit<4;omit++){
    int j=(omit+1)%4,k=(omit+2)%4,l=(omit+3)%4,y[4];
    for(int e=0;e<4;e++){
      int u=(e+1)%4,v=(e+2)%4,w=(e+3)%4;
      y[e]=(e%2?-1:1)*(a[u][j]*(a[v][k]*a[w][l]-a[w][k]*a[v][l])
           -a[u][k]*(a[v][j]*a[w][l]-a[w][j]*a[v][l])
           +a[u][l]*(a[v][j]*a[w][k]-a[w][j]*a[v][k]));
    }
    if(y[0]<0) for(int& h:y) h=-h;
    if(*min_element(y,y+4)<=0) continue;
    if(y[0]*a[0][omit]+y[1]*a[1][omit]+y[2]*a[2][omit]+y[3]*a[3][omit]<=0) return 0;
  }
  return 1;
}
''')
cross=[d for d,(i,j) in enumerate(pairs) if i!=j]
diag=[d for d,(i,j) in enumerate(pairs) if i==j]
def matrix(level,used):
    code=['int a[4][4];']
    for i,j in product(range(n),repeat=2):
        terms=[]
        for k in range(n):
            ds,q=tbl[i,j,k]
            keep=[]
            for axis in reversed(range(len(ds))):
                if ds[axis] not in used: q=q.max(axis=axis)
            for d in ds:
                if d in used: keep.append(d)
            name=f't{level}_{i}{j}{k}'
            arr(name,q)
            ix='0'
            for d in keep: ix=f'({ix}*{len(groups[d])}+c{d})'
            terms.append(f'{name}[{ix}]')
        code.append(f'a[{i}][{j}]=min('+'{'+','.join(terms)+'});')
    return code
top=matrix(0,cross); full=matrix(1,cross+diag)
src.append('int main(){long long all=0,crosspass=0,pass=0,named=0;')
def loops(ds):
    for d in ds: src.append(f'for(int c{d}=0;c{d}<{len(groups[d])};c{d}++)'+'{')
loops(cross)
src.extend(top)
src.append('++all; if(!feasible(a))continue; ++crosspass;')
loops(diag)
src.extend(full)
src.append('if(feasible(a)){++pass; named+=1LL*'+'*'.join(f'w{d}[c{d}]' for d in cross+diag)+';}')
src.append('}'*len(pairs))
src.append('printf("cross profiles %lld pass %lld; full profiles passing %lld, representing %lld named assignments\\n",all,crosspass,pass,named);}')
with TemporaryDirectory() as td:
    path=Path(td)/'profiles.cpp'; path.write_text('\n'.join(src)); exe=str(Path(td)/'profiles')
    subprocess.run([shutil.which('g++') or 'clang++','-O3','-std=c++17',str(path),'-o',exe],check=True)
    subprocess.run([exe],check=True)
```
