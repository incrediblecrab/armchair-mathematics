```python
from itertools import combinations, permutations, product
from collections import Counter
import numpy as np
import subprocess, tempfile, time
from pathlib import Path

T = time.monotonic()
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b
def rel(g,o):
    p = {v:1<<i for i,v in enumerate(o)}
    return tuple(sum(p[w] for w in bits(g[v])) for v in o)
def bfs(g):
    def go(o,m,i):
        if len(o)==len(g):
            yield rel(g,o)
        else:
            nb=g[o[i]] & ~m
            for z in permutations(bits(nb)):
                yield from go(o+z,m|nb,i+1)
    for r in range(len(g)):
        yield from go((r,),1<<r,0)
def parents(n):
    seen=set()
    g=[0]*n
    def go(i,k):
        if i==k:
            if k==n and tuple(g) not in seen:
                a=tuple(g)
                seen.update(bfs(a))
                yield a
            return
        d=3-g[i].bit_count()
        avail=[v for v in range(i+1,k) if g[v].bit_count()<3]
        for j in range(max(0,d+k-n),min(d,len(avail))+1):
            end=k+d-j
            for old in combinations(avail,j):
                ns=old+tuple(range(k,end))
                m=sum(1<<v for v in ns)
                g[i]^=m
                for v in ns: g[v]^=1<<i
                yield from go(i+1,end)
                for v in ns: g[v]^=1<<i
                g[i]^=m
    return list(go(0,1))
def canon(g):
    p=sum(1<<i for i,r in enumerate(g) if r.bit_count()==2)
    def go(part):
        while True:
            new=[]
            for cell in part:
                groups={}
                for v in bits(cell):
                    k=tuple((g[v]&c).bit_count() for c in part)
                    groups[k]=groups.get(k,0)|(1<<v)
                new.extend(groups[k] for k in sorted(groups))
            if len(new)==len(part): break
            part=new
        if len(part)==len(g): return rel(g,[c.bit_length()-1 for c in part])
        _,j=min((c.bit_count(),j) for j,c in enumerate(part) if c&(c-1))
        c=part[j]
        return min(go(part[:j]+[1<<v,c^(1<<v)]+part[j+1:]) for v in bits(c))
    return go([v for v in (p,((1<<len(g))-1)^p) if v])
def census():
    F=[]
    for n,expected in [(4,1),(6,2),(8,5),(10,19),(12,85),(14,1)]:
        if n<14: P=parents(n)
        else:
            g=[0]*14
            for i in range(7):
                for d in (0,1,3):
                    j=7+(i+d)%7
                    g[i]|=1<<j
                    g[j]|=1<<i
            P=[tuple(g)]
        assert len(P)==expected
        s=set()
        for g in P:
            E=[(i,j) for i in range(n) for j in bits(g[i]) if j>i]
            for (a,b),(c,d) in combinations(E,2):
                if len({a,b,c,d})<4: continue
                f=list(g)
                for u,v in [(a,b),(c,d)]:
                    f[u]^=1<<v
                    f[v]^=1<<u
                m=fr=1
                while fr:
                    nb=0
                    for v in bits(fr): nb|=f[v]
                    fr=nb & ~m
                    m|=fr
                if m.bit_count()==n: s.add(canon(f))
        F.extend(sorted(s))
    assert len(F)==2122
    return F
F=census()
orders=list(permutations(range(4)))
def norm(t):
    d={}
    return tuple(d.setdefault(v,len(d)) for v in t)

# The file system is private to this run. Rebuild all inputs here.
src=r'''
#include <algorithm>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <vector>
#include <utility>
using namespace std;
int n,q,g[16],ord[16],pos[16],col[16],pw[8],nb[4][2],np[16],pre[16][3],nt[16];
pair<int,int> testp[16][3];
vector<int32_t> lut;
vector<unsigned char> sig;
long long leaves=0;
void emit(){
 ++leaves; int m[4],base=0;
 for(int i=0;i<4;i++){
  int a=col[nb[i][0]],b=col[nb[i][1]];
  base+=col[i]*pw[i];
  m[i]=(a==b?(((1<<q)-1)^(1<<a)):((1<<a)|(1<<b))) & ~(1<<col[i]);
 }
 for(int a=m[0];a;a&=a-1){int h=base+__builtin_ctz(a)*pw[4];
 for(int b=m[1];b;b&=b-1){int j=h+__builtin_ctz(b)*pw[5];
 for(int c=m[2];c;c&=c-1){int k=j+__builtin_ctz(c)*pw[6];
 for(int d=m[3];d;d&=d-1){
 int z=lut[k+__builtin_ctz(d)*pw[7]]; if(z<0) abort();
 sig[z/8]|=1u<<(z%8);}}}}
}
void go(int i,int used){
 if(i==n){emit();return;}
 int m=(1<<min(q,used+1))-1;
 for(int j=0;j<np[i];j++) m&=~(1<<col[pre[i][j]]);
 for(int j=0;j<nt[i];j++){
  auto ab=testp[i][j];int a=col[ab.first],b=col[ab.second];
  if(a==b)m&=~(1<<a);else m&=(1<<a)|(1<<b);
 }
 for(;m;m&=m-1){int c=__builtin_ctz(m);col[ord[i]]=c;go(i+1,max(used,c+1));}
}
int main(int argc,char**argv){
 q=atoi(argv[1]);int M=atoi(argv[2]);pw[0]=1;
 for(int i=1;i<8;i++)pw[i]=pw[i-1]*q;
 lut.resize(pw[7]*q);FILE *f=fopen(argv[3],"rb");
 if(!f||fread(lut.data(),4,lut.size(),f)!=lut.size())return 2;
 while(scanf("%d",&n)==1){
  for(int i=0;i<n;i++)if(scanf("%d",&g[i])!=1)return 3;
  int done=0;
  for(int i=0;i<n;i++){
   int best=-1,score=-1000;
   for(int v=0;v<n;v++)if(!(done>>v&1)){
    int s=12*__builtin_popcount(g[v]&done);
    for(int u=4;u<n;u++)if(g[u]>>v&1){
     int k=__builtin_popcount(g[u]&done);s+=k==2?22:k==1?3:0;}
    if(s>score){best=v;score=s;}
   }
   ord[i]=best;pos[best]=i;done|=1<<best;np[i]=nt[i]=0;
  }
  for(int v=0;v<n;v++){
   vector<int> a;
   for(int u=0;u<n;u++)if(g[v]>>u&1){
    a.push_back(u); if(pos[u]<pos[v])pre[pos[v]][np[pos[v]]++]=u;
   }
   if(v<4){if(a.size()!=2)abort();nb[v][0]=a[0];nb[v][1]=a[1];}
   else{if(a.size()!=3)abort();
    sort(a.begin(),a.end(),[](int u,int w){return pos[u]<pos[w];});
    int j=pos[a[2]];testp[j][nt[j]++]={a[0],a[1]};
   }
  }
  sig.assign((M+7)/8,0);go(0,0);
  fwrite(sig.data(),1,sig.size(),stdout);
 }
 fprintf(stderr,"%lld internal partition leaves",leaves);
}
'''
def pack(a,axis=-1):
    return np.packbits(a,axis=axis,bitorder="little")
def integer(a):
    return int.from_bytes(a.tobytes(),"little")
def unpack(ints,m):
    b=b"".join(v.to_bytes((m+7)//8,"little") for v in ints)
    return np.unpackbits(np.frombuffer(b,dtype=np.uint8).reshape(len(ints),-1),
                         axis=1,count=m,bitorder="little")
transfer={}
patterns={}
trans={}
diag={}
with tempfile.TemporaryDirectory() as td:
    W=Path(td)
    exe=W/"enum"
    subprocess.run(["c++","-x","c++","-std=c++17","-O3","-o",str(exe),"-"],
                   input=src.encode(),check=True)
    data="".join(" ".join(map(str,(len(g),*g)))+"\n" for g in F).encode()
    for q in (4,5):
        S=[s for s in product(range(q),repeat=4) if s[0]!=s[1] and s[2]!=s[3]]
        pats=patterns[q]=sorted({norm(s+t) for s in S for t in S})
        ids={t:i for i,t in enumerate(pats)}
        diag[q]=sum(1<<i for i,t in enumerate(pats) if t[:4]==t[4:])
        trans[q]=[ids[norm(t[4:]+t[:4])] for t in pats]
        raw=sorted({norm((t[1],t[3],t[4],t[6],t[0],t[2],t[5],t[7])) for t in pats})
        rid={t:i for i,t in enumerate(raw)}
        lut=np.full(q**8,-1,dtype=np.int32)
        for k,r in enumerate(product(range(q),repeat=8)):
            t=r[::-1]
            if all(t[i]!=t[i+4] for i in range(4)):
                lut[k]=rid[norm(t)]
        lut.tofile(W/"lut")
        run=subprocess.run([str(exe),str(q),str(len(raw)),str(W/"lut")],
                           input=data,capture_output=True,check=True)
        a=np.unpackbits(np.frombuffer(run.stdout,dtype=np.uint8).reshape(len(F),-1),
                        axis=1,count=len(raw),bitorder="little")
        assert len(raw)==len(pats)=={4:868,5:1444}[q]
        ar=[]
        for o in orders:
            inv=tuple(o.index(i) for i in range(4))
            k=tuple((1,3,4,6)[i] for i in inv)+tuple((0,2,5,7)[i] for i in inv)
            idx=[rid[norm(tuple(t[j] for j in k))] for t in pats]
            ar.extend(map(integer,pack(a[:,idx],1)))
        transfer[q]=ar
        print("q",q,run.stderr.decode(),"distinct ordered relations",len(set(ar)),
              "empty ordered entries",ar.count(0),"elapsed",round(time.monotonic()-T,1),flush=True)

# Directly evaluate the first fragment on all eight boundary coordinates, independently.
for q in (4,5):
    val=0
    for i,t in enumerate(patterns[q]):
        p=(t[1],t[3],t[4],t[6])
        e=(t[0],t[2],t[5],t[7])
        if all(all(p[v]!=p[w] for w in bits(F[0][v])) and
               len({e[v],*(p[w] for w in bits(F[0][v]))})==2 for v in range(4)):
            val|=1<<i
    assert val==transfer[q][0]
pairs=list(zip(transfer[4],transfer[5]))
assert all(b or not a for a,b in pairs)
print("distinct paired generators",len(set(pairs)),"four-empty five-feasible entries",
      sum(not a and bool(b) for a,b in pairs),flush=True)

# A distinct 4-relation is the letter for the rejection test. For a chosen
# five-colour walk, its occurrences can independently choose ANY generator
# with that 4-relation. Keep each original pair and a rebuilding index.
rep={pair:i for i,pair in enumerate(pairs)}
G={}
for a,b in rep:
    if b: G[a]=G.get(a,0)|b
A=sorted(G,key=lambda a:(a.bit_count(),a))
B=[G[a] for a in A]
def describe(i):
    o,j=divmod(i,len(F))
    return (F[j],orders[o])
for a,b in rep:
    if not a&diag[4] and b&diag[5]:
        f,o=describe(rep[a,b])
        simple=all(not(f[o[j]]>>o[j+2]&1) for j in range(2))
        print("ONE potential hit",f,o,"simple",simple,flush=True)
        if simple: break

def colbits(sig,q,transpose=False):
    a=unpack(sig,len(patterns[q]))
    if transpose: a=a[:,trans[q]]
    return [integer(v) for v in pack(a.T,1)]
def orcols(cols,mask,seq,full):
    out=0
    for k in seq:
        if mask>>k&1:
            out|=cols[k]
            if out==full: break
    return out
idx4=colbits(A,4,True)
idx5=colbits(B,5,True)
full=(1<<len(A))-1
seq4=sorted(range(len(idx4)),key=lambda i:-idx4[i].bit_count())
seq5=sorted(range(len(idx5)),key=lambda i:-idx5[i].bit_count())
fail4=hit2=0
first=None
for i,(a,b) in enumerate(zip(A,B)):
    fail=full^orcols(idx4,a,seq4,full)
    if not fail: continue
    fail4+=fail.bit_count()
    hit=fail & orcols(idx5,b,seq5,full)
    hit2+=hit.bit_count()
    if hit and first is None: first=(i,next(bits(hit)))
print("length 2 ordered four-relation groups",len(A)**2,
      "four-failures",fail4,"five-feasible among failures",hit2,flush=True)
if first:
    i,j=first
    for (a,b),x in rep.items():
        if a!=A[i]: continue
        bt=integer(pack(unpack([b],len(patterns[5]))[:,trans[5]],1)[0])
        y=next((z for (c,d),z in rep.items() if c==A[j] and d&bt),None)
        if y is not None:
            print("TWO hit fragments (adjacency masks; L0,L1,R0,R1)",describe(x),describe(y))
            break

# Safe minimisation for arbitrarily long words: replace a letter by a
# contained 4-relation only if it preserves the particular realised 5-orbit.
# Keep the masks of five-orbits not already served by a smaller relation.
core=[]
for a,b in zip(A,B):
    fresh=b
    for c,d in core:
        if c&a==c:
            fresh&=~d
            if not fresh: break
    if fresh: core.append((a,fresh))
print("orbit-wise minimal generators",len(core),
      "four-support-size histogram",Counter(a.bit_count()//50 for a,b in core),
      "effective five-orbits total",sum(b.bit_count() for a,b in core),
      "elapsed",round(time.monotonic()-T,1),flush=True)
# Portable reduced data for the next run when small. A word using a core
# letter and one of its effective orbits can be lifted using the census above.
import zlib,base64
buf=b"".join(a.to_bytes(109,"little")+b.to_bytes(181,"little") for a,b in core)
enc=base64.b85encode(zlib.compress(buf,9)).decode()
print("portable core length",len(enc))
if len(enc)<=7500: print("CORE",enc)
```
