```python
from itertools import permutations, product, combinations_with_replacement
from math import prod
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil
import numpy as np

G = [p for p in permutations(range(4)) if sum(p[a]>p[b] for a in range(4) for b in range(a+1,4))%2==0]
mul = [[G.index(tuple(g[h[i]] for i in range(4))) for h in G] for g in G]
inv = [p.index(0) for p in mul]
s,t = G.index((1,0,3,2)),G.index((1,2,0,3))
H = [[0],[0,s],[0,t,mul[t][t]],[0,s]]
n = 4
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
def block(i,j): return pairs.index((min(i,j),max(i,j)))
O,groups,weights,deg,canon={},[],[],{},{}
for i,j in pairs:
    A=sorted({bits(act[j][g][x] for g in H[i]) for x in range(len(rep[j]))})
    ab=[(a,bits(x for x,g in enumerate(rep[i]) if a>>act[j][inv[g]][0]&1)) for a in A]
    if i==j: ab=[(a,b) for a,b in ab if a<b]
    oo=[]
    for z in product(range(3),repeat=len(ab)):
        f=sum(a for (a,b),c in zip(ab,z) if c==1)
        r=sum(b for (a,b),c in zip(ab,z) if c==2)
        oo.append((f|r,f|r) if i==j else (f,r))
    if (i,j)==(0,1):
        col=[(f,sum(a for a,b in ab if b&r)) for f,r in oo]
        key=[min((shift(f,p),shift(h,p)) for p in act[1]) for f,h in col]
        canon={u:key.count(c) for u,c in enumerate(col) if c==key[u]}
        assert len(canon)==87
    O[i,j]=np.array([a for a,b in oo]); O[j,i]=np.array([b for a,b in oo])
    keys=[(a.bit_count(),b.bit_count()) for a,b in oo]
    profiles=sorted(set(keys))
    gs=[[u for u,k in enumerate(keys) if k==v] for v in profiles]
    groups.append(gs); weights.append(list(map(len,gs)))
    deg[i,j]=[a for a,b in profiles]; deg[j,i]=[b for a,b in profiles]

D={ij:np.unique(a) for ij,a in O.items()}
index={ij:np.searchsorted(D[ij],a) for ij,a in O.items()}
pop=np.array([i.bit_count() for i in range(4096)],dtype=np.uint16)
def reduce_groups(a,axis,gs,op):
    return np.stack([op.reduce(np.take(a,g,axis=axis),axis=axis) for g in gs],axis=axis)

blob=[]; length=0
def store(a):
    global length
    a=np.asarray(a,dtype=np.uint16).ravel()
    pos=length; length+=a.size; blob.append(a)
    return pos
def at(off,ix): return f'data_[{off}+({ix})]'
def table(a,args):
    assert a.ndim==len(args)
    ix='0'
    for k,arg in zip(a.shape,args): ix=f'(({ix})*{k}+{arg})'
    return at(store(a),ix)

cross=[d for d,(i,j) in enumerate(pairs) if i!=j]
diag=[d for d,(i,j) in enumerate(pairs) if i==j]
order=[block(*p) for p in [(0,1),(1,3),(0,3),(0,2),(0,0),(1,2),(2,3),(1,1),(3,3)]]
levels=[set(order[:l])|{block(2,2)} for l in range(len(order)+1)]
base=[{},{}]
packed=[{} for _ in levels]
for i,j,k in product(range(n),repeat=3):
    inc=[(i,j),(i,k),(k,j)]
    ids=[block(*p) for p in inc]
    ds=sorted(set(ids))
    a,b,c=(D[p] for p in inc)
    step=np.zeros((len(b),len(c)),dtype=np.uint16)
    for x,f in enumerate(b):
        for y,g in enumerate(c):
            v=0
            for e in elems(int(f)): v|=shift(int(g),act[j][rep[k][e]])
            step[x,y]=v
    raw=a.astype(np.uint16)[:,None,None]|step[None,:,:]
    if len(ds)==3:
        raw=raw.transpose(tuple(ids.index(d) for d in ds))
        directional=[inc[ids.index(d)] for d in ds]
        gs=[[np.unique(index[p][g]) for g in groups[d]] for d,p in zip(ds,directional)]
        actual=[f'fi[{u}][{v}]' for u,v in directional]
    else:
        ix=np.ix_(*(np.arange(len(O[pairs[d]])) for d in ds))
        raw=raw[tuple(index[p][ix[ds.index(d)]] for p,d in zip(inc,ids))]
        gs=[groups[d] for d in ds]
        actual=[f'h[{d}]' for d in ds]
    cache={}
    for l,fixed in enumerate(levels):
        use=tuple(d in fixed for d in ds)
        if use not in cache:
            meet=raw
            mn=pop[raw]
            for z,known in enumerate(use):
                if not known:
                    meet=reduce_groups(meet,z,gs[z],np.bitwise_and)
                    mn=reduce_groups(mn,z,gs[z],np.minimum)
            args=[actual[z] if known else f'c[{ds[z]}]' for z,known in enumerate(use)]
            cache[use]=table((mn<<12)|meet,args)
        packed[l][i,j,k]=cache[use]
    mn=pop[raw]
    for z in range(len(ds)): mn=reduce_groups(mn,z,gs[z],np.minimum)
    shape=[1]*len(ds); shape[ds.index(ids[0])]=-1
    ub=2*np.array(deg[i,j],dtype=int).reshape(shape)-mn
    for l,known in enumerate([cross,cross+diag]):
        q=ub
        for z in reversed(range(len(ds))):
            if ds[z] not in known: q=q.max(axis=z)
        base[l][i,j,k]=table(q+12,[f'c[{d}]' for d in ds if d in known])

S=[r'''
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
static vector<unsigned short> data_;
static int c[10],h[10],fi[4][4];
static long long vis[10],ruled[10],crossPass,profiles,named;
static bool strictPossible(const int a[4][4]){
  for(int i=0;i<4;i++) if(*max_element(a[i],a[i]+4)<=0) return false;
  for(int i=0;i<4;i++) for(int j=0;j<i;j++){
    int lo=0,ld=1,hi=1,hd=0;
    bool ok=true;
    for(int k=0;k<4;k++){
      int p=a[i][k],q=a[j][k];
      if(q>0){if(p>=0){ok=false;break;} if(!hd || -p*hd<hi*q){hi=-p;hd=q;}}
      if(q==0 && p>0){ok=false;break;}
      if(q<0 && p*ld>lo*(-q)){lo=p;ld=-q;}
    }
    if(ok && (!hd || lo*hd<=hi*ld)) return false;
  }
  for(int omit=0;omit<4;omit++){
    int u=(omit+1)%4,v=(omit+2)%4,w=(omit+3)%4;
    for(int j=0;j<4;j++) for(int k=0;k<j;k++){
      int x=a[v][j]*a[w][k]-a[w][j]*a[v][k];
      int y=a[w][j]*a[u][k]-a[u][j]*a[w][k];
      int z=a[u][j]*a[v][k]-a[v][j]*a[u][k];
      if(x<0){x=-x;y=-y;z=-z;}
      if(x<=0 || y<=0 || z<=0) continue;
      bool ok=true;
      for(int l=0;l<4;l++) if(x*a[u][l]+y*a[v][l]+z*a[w][l]>0) ok=false;
      if(ok) return false;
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
    if(y[0]<0) for(int& z:y) z=-z;
    if(*min_element(y,y+4)<=0) continue;
    if(y[0]*a[0][omit]+y[1]*a[1][omit]+y[2]*a[2][omit]+y[3]*a[3][omit]<=0) return false;
  }
  return true;
}
''']
degix={p:at(store(deg[p]),f'c[{block(*p)}]') for p in O}
dix={p:store(index[p]) for p in O}
maskoff={p:store(a) for p,a in O.items()}
ws=[store(w) for w in weights]
iterdata={}
for d,gs in enumerate(groups):
    off=[0]; vals=[]; mult=[]
    for g in gs:
        for u in g:
            m=canon.get(u,0) if d==block(0,1) else 1
            if m:
                vals.append(u); mult.append(m)
        assert sum(mult[off[-1]:])==len(g)
        off.append(len(vals))
    iterdata[d]=tuple(map(store,[off,vals,mult]))

for l in reversed(range(len(levels))):
    S.append(f'static __attribute__((noinline)) void walk{l}(long long m)'+'{')
    S.append(f'++vis[{l}]; int a[4][4];')
    for i,j in product(range(n),repeat=2):
        terms=[packed[l][i,j,k] for k in range(n)]
        S.append('{int z[4]={'+','.join(terms)+'};')
        S.append(f'a[{i}][{j}]=2*{degix[i,j]}-max(int(*max_element(z,z+4)>>12),'
                 '__builtin_popcount((z[0]|z[1]|z[2]|z[3])&4095));}')
    S.append(f'if(!strictPossible(a))'+'{'+f'ruled[{l}]+=m;return;'+'}')
    if l==len(order):
        S.append('puts("NO DUAL: quotient, first masks"); for(auto& row:a) printf("%d %d %d %d\\n",row[0],row[1],row[2],row[3]);')
        for p in product(range(n),repeat=2):
            S.append(f'printf("%d ",{at(maskoff[p],f"h[{block(*p)}]")});')
        S.append('puts("");exit(2);}')
    else:
        d=order[l]; i,j=pairs[d]; start,vals,mults=iterdata[d]
        S.append(f'm/={at(ws[d],f"c[{d}]")};')
        S.append(f'for(int u={at(start,f"c[{d}]")};u<{at(start,f"c[{d}]+1")};++u)'+'{')
        S.append(f'h[{d}]={at(vals,"u")};')
        for p in sorted({(i,j),(j,i)}):
            S.append(f'fi[{p[0]}][{p[1]}]={at(dix[p],f"h[{d}]")};')
        S.append(f'walk{l+1}(m*{at(mults,"u")});'+'}}')

for l in range(2):
    S.append(f'static bool base{l}()'+'{int a[4][4];')
    for i,j in product(range(n),repeat=2):
        S.append(f'a[{i}][{j}]=int(min('+'{'+','.join(base[l][i,j,k] for k in range(n))+'}))-12;')
    S.append('return strictPossible(a);}')

S.append('int main(int argc,char** argv){')
S.append(f'data_.resize({length}); FILE* f=fopen(argv[1],"rb");'
         'if(!f || fread(data_.data(),2,data_.size(),f)!=data_.size())return 3; fclose(f);')
for l,ds in enumerate([cross,diag]):
    for d in ds: S.append(f'for(c[{d}]=0;c[{d}]<{len(groups[d])};++c[{d}])'+'{')
    S.append(f'if(!base{l}())continue;')
    if l==0: S.append('++crossPass;')
S.append('++profiles;long long m=1LL*'+'*'.join(at(ws[d],f'c[{d}]') for d in range(len(pairs)))+';named+=m;walk0(m);')
S.append('}'*len(pairs))
S.append('printf("cross pass %lld; full pass %lld representing %lld\\n",crossPass,profiles,named);'
         'long long total=0; for(int i=0;i<10;i++){printf("depth %d: tested %lld boxes, ruled out %lld named\\n",i,vis[i],ruled[i]);total+=ruled[i];}'
         'return crossPass==1715630 && profiles==9362 && named==4930470000LL && total==named?0:1;}')
print("All named assignments:",prod(len(O[p]) for p in pairs),
      "; table bytes:",2*length,"; refinement order:",[pairs[d] for d in order],flush=True)
with TemporaryDirectory() as td:
    dest=Path(td)
    (dest/'check.cpp').write_text('\n'.join(S))
    np.concatenate(blob).tofile(dest/'tables')
    subprocess.run([shutil.which('g++') or 'clang++','-O3','-march=native','-std=c++17',
                    str(dest/'check.cpp'),'-o',str(dest/'check')],check=True)
    subprocess.run([str(dest/'check'),str(dest/'tables')],check=True)
```
