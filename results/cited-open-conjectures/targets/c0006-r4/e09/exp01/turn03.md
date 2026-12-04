```python
import base64, itertools, math, shutil, struct, subprocess, tempfile, time, zlib
from pathlib import Path
from pysat.solvers import Solver
from pysat.formula import IDPool

# Regenerate the table in this run; also print a portable copy for later runs.
cpp = r'''
#include <cstdio>
#include <cstdint>
int w[20],c[4]; unsigned A[20];
void dfs(int i,uint64_t code) {
 if(i<20){
  for(int r=0;r<4;r++)if(c[r]<5&&(!r||c[r]<c[r-1])){
   w[i]=r;c[r]++;dfs(i+1,code|(uint64_t(r)<<(2*i)));c[r]--;
  }
  return;
 }
 unsigned m[4]={},lo=0,hi=(1u<<20)-1;
 for(int j=0;j<20;j++)m[w[j]]|=1u<<j;
 for(int r=0;r<4;r++){
  lo|=m[r];unsigned s=m[r];
  while(s){int j=__builtin_ctz(s);s&=s-1;
   A[j]=(hi&((1u<<j)-1))|(lo&~((2u<<j)-1));
  }hi^=m[r];
 }
 int mask=0;
 for(int t=0;t<=8;t++){
  unsigned L[20],C[20],seen=0,pool=0;bool bad=false;
  for(int j=0;j<20;j++){unsigned a=A[(20+j-t)%20];
   L[j]=((a<<t)|(a>>(20-t)))&((1u<<j)-1);C[j]=seen;seen|=L[j];}
  for(int j=19;j>=0;j--){unsigned b=pool&L[j],u=b&-b;
   if(b&&(C[j]&L[j]&-(u<<1))){bad=true;break;}
   pool|=L[j]&(L[j]-1);
  }
  if(!bad)mask|=1<<t;
 }
 if(mask)std::printf("%llx %x\n",(unsigned long long)code,mask);
}
int main(){dfs(0,0);}
'''
with tempfile.TemporaryDirectory() as d:
    exe = str(Path(d)/"filter")
    subprocess.run([shutil.which("c++") or "g++","-O3","-x","c++","-","-o",exe],
                   input=cpp,text=True,check=True)
    words = sorted(tuple(int(x,16) for x in l.split()) for l in
                   subprocess.check_output([exe],text=True).splitlines())
assert [sum(bool(m&(1<<t)) for w,m in words) for t in range(9)] == [125,75,75,125,75,35,45,90,200]
raw = b''.join(w.to_bytes(5,'little')+m.to_bytes(2,'little') for w,m in words)
print("Portable words (7-byte little-endian records: word[5], split-mask[2]):",
      base64.b85encode(zlib.compress(raw,9)).decode(), flush=True)

def build(h):
    p=IDPool(); new=p.id; F=[]
    # Two-way totalizer, output[k-1] means count >= k. Truncation does not
    # force an upper bound unless the last output is explicitly negated.
    def unary(x,lim):
        if len(x)==1:return x
        m=len(x)//2
        a,b=unary(x[:m],lim),unary(x[m:],lim)
        z=[new() for _ in range(min(lim,len(a)+len(b)))]
        for i in range(len(a)+1):
            for j in range(len(b)+1):
                k=i+j
                if k and k<=len(z):
                    F.append(([-a[i-1]] if i else [])+([-b[j-1]] if j else [])+[z[k-1]])
                if k<len(z):
                    F.append(([a[i]] if i<len(a) else [])+([b[j]] if j<len(b) else [])+[-z[k]])
        return z
    E={}
    for i,j in itertools.combinations(range(28),2):E[i,j]=E[j,i]=new()
    slack=[]
    for i in range(28):
        z=unary([E[i,j] for j in range(28) if j!=i],16)
        F.append([z[6+(i<h)]])
        F.append([-z[7 if i==h else 15]])
        if i!=h:slack+=z[7:15]
    F.append([-unary(slack,9)[8]])
    # No left-first blue AP6: extend alternately at the right and left endpoint.
    Q={(i,j):E[i,j] for i,j in itertools.combinations(range(28),2)}
    for r in range(1,5):
        nxt={}
        for u in range(28):
            seen=None
            for key in ([(i,u) for i in range(u)] if r%2 else
                        [(u,j) for j in reversed(range(u+1,28))]):
                if seen is not None:
                    if r==4:F.append([-seen,-E[key]])
                    else:
                        z=new();nxt[key]=z;F.append([-seen,-E[key],z])
                if key in Q:
                    if seen is None:seen=Q[key]
                    else:
                        z=new();F.extend([[-seen,z],[-Q[key],z]]);seen=z
        Q=nxt
    # Red increasing paths of exactly four edges, followed by two closing edges.
    Q={(i,j):-E[i,j] for i,j in itertools.combinations(range(28),2)}
    for r in range(2,5):
        nxt={}
        for i in range(28):
            for j in range(i+r,27):
                z=new();nxt[i,j]=z
                for a in range(i+r-1,j):F.append([-Q[i,a],E[a,j],z])
        Q=nxt
    for (i,j),z in Q.items():
        for f in range(j+1,28):F.append([-z,E[j,f],E[i,f]])
    seq=[*range(h+1,28),*range(h)]
    choices=[(w,m,new()) for w,m in words if m&((2<<h)-1)]
    F.append([s for w,m,s in choices])
    W=[[new() for r in range(4)] for k in range(20)]
    for row in W:
        F.extend([[-a,-b] for a,b in itertools.combinations(row,2)])
    for w,m,s in choices:
        for i,row in enumerate(W):F.append([-s,row[(w>>(2*i))&3]])
    S=[{b:new() for b in range(max(0,i-20),min(7,i)+1)} for i in range(28)]
    F.append([S[0][0]])
    for i,j in enumerate(seq):
        e=E[h,j]
        for b,z in S[i].items():
            for lit,nb in ((-e,b+1),(e,b)):
                F.append([-z,lit]+([S[i+1][nb]] if nb in S[i+1] else []))
    for b,y in S[27-h].items():
        t=h-7+b
        for w,m,s in choices:
            if t<0 or not(m&(1<<t)):F.append([-y,-s])
    R=[[new() for _ in range(4)] for i in seq]
    for i,j in enumerate(seq):
        for b,z in S[i].items():
            if i-b<20:
                for r in range(4):F.append([-z,E[h,j],-W[i-b][r],R[i][r]])
    for i,j in itertools.combinations(range(27),2):
        for a in range(4):
            for b in range(a+1):F.append([-R[i][a],-R[j][b],E[seq[i],seq[j]]])
    return F,E,p.top

def verify(model,E):
    blue=set(x for x in model if x>0)
    rc=ap=0
    for a,b,c,d,e,f in itertools.combinations(range(28),6):
        rc+=all(E[i,j] not in blue for i,j in ((a,b),(b,c),(c,d),(d,e),(e,f),(a,f)))
        ap+=all(E[i,j] in blue for i,j in ((a,f),(b,f),(b,e),(c,e),(c,d)))
    redmask=sum(1<<i for i,k in enumerate(itertools.combinations(range(28),2)) if E[k] not in blue)
    return math.comb(28,6),rc,ap,hex(redmask)
for h in (8,0,7,1,6,2,5,3,4):
    start=time.monotonic()
    F,E,nv=build(h)
    with Solver(name="cadical195",bootstrap_with=F) as s:
        s.conf_budget(3000)
        ans=s.solve_limited()
        print("first full",h+1,"variables",nv,"clauses",len(F),"result",ans,
              "conflicts",s.accum_stats()["conflicts"],"seconds",round(time.monotonic()-start,2),flush=True)
        if ans:
            print("all-six-tuples, red cycles, blue paths, red mask:",verify(s.get_model(),E),flush=True)
            break
```
