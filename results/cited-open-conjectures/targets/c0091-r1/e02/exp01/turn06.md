```python
# Rebuild the census locally and look for letters that can be ruled out of
# EVERY bad cyclic word, not just words up to a specified length.
import base64,zlib,time
setup=r'''
from itertools import product,permutations,combinations
from collections import Counter,defaultdict,deque
from pathlib import Path
import tempfile,subprocess
import numpy as np
def bits(x):
    while x:
        b=x&-x;yield b.bit_length()-1;x^=b
def rel(g,o):
    h={v:1<<i for i,v in enumerate(o)}
    return tuple(sum(h[w] for w in bits(g[v])) for v in o)
def bfs(g):
    def go(o,m,i):
        if len(o)==len(g):yield rel(g,o);return
        a=g[o[i]]&~m
        for z in permutations(bits(a)):yield from go(o+z,m|a,i+1)
    for r in range(len(g)):yield from go((r,),1<<r,0)
def parents(n):
    g=[0]*n;seen=set()
    def go(i,k):
        if i==k:
            if k==n and tuple(g) not in seen:
                t=tuple(g);seen.update(bfs(t));yield t
            return
        d=3-g[i].bit_count()
        av=[v for v in range(i+1,k) if g[v].bit_count()<3]
        for j in range(max(0,k+d-n),min(d,len(av))+1):
            end=k+d-j
            for old in combinations(av,j):
                ns=old+tuple(range(k,end));m=sum(1<<v for v in ns)
                g[i]^=m
                for v in ns:g[v]^=1<<i
                yield from go(i+1,end)
                for v in ns:g[v]^=1<<i
                g[i]^=m
    return list(go(0,1))
def canon(g):
    p=sum(1<<v for v,r in enumerate(g) if r.bit_count()==2)
    def go(cc):
        while True:
            out=[]
            for c in cc:
                k={}
                for v in bits(c):
                    s=tuple((g[v]&d).bit_count() for d in cc)
                    k[s]=k.get(s,0)|1<<v
                out.extend(k[s] for s in sorted(k))
            if len(out)==len(cc):break
            cc=out
        if len(cc)==len(g):return rel(g,[d.bit_length()-1 for d in cc])
        _,j=min((d.bit_count(),j) for j,d in enumerate(cc) if d&(d-1))
        d=cc[j]
        return min(go(cc[:j]+[1<<v,d^(1<<v)]+cc[j+1:]) for v in bits(d))
    return go([d for d in (p,((1<<len(g))-1)^p) if d])
F=[]
for n in (4,6,8,10,12,14):
    if n<14:P=parents(n)
    else:
        g=[0]*14
        for i in range(7):
            for d in (0,1,3):
                j=7+(i+d)%7;g[i]|=1<<j;g[j]|=1<<i
        P=[tuple(g)]
    fs=set()
    for g in P:
        ed=[(i,j) for i in range(n) for j in bits(g[i]) if j>i]
        for (a,b),(c,d) in combinations(ed,2):
            if len({a,b,c,d})<4:continue
            f=list(g)
            for u,v in ((a,b),(c,d)):f[u]^=1<<v;f[v]^=1<<u
            m=fr=1
            while fr:
                nb=0
                for v in bits(fr):nb|=f[v]
                fr=nb&~m;m|=fr
            if m.bit_count()==n:fs.add(canon(f))
    F.extend(sorted(fs))
assert len(F)==2122
def norm(t):
    d={};return tuple(d.setdefault(v,len(d)) for v in t)
def integer(x):return int.from_bytes(x.tobytes(),"little")
def pack(a):return np.packbits(a,axis=-1,bitorder="little")
def unpack(V,m):
    b=b"".join(v.to_bytes((m+7)//8,"little") for v in V)
    return np.unpackbits(np.frombuffer(b,dtype=np.uint8).reshape(len(V),-1),axis=1,count=m,bitorder="little")
orders=list(permutations(range(4)))
src="""
#include <bits/stdc++.h>
using namespace std;
int n,q,g[16],ord[16],pii[16],col[16],pw[8],nb[4][2],np[16],pre[16][3],nt[16];
pair<int,int> ck[16][3];vector<int32_t>L;vector<unsigned char>S;
void go(int i,int used){
 if(i==n){
 int m[4],base=0;
 for(int k=0;k<4;k++){int a=col[nb[k][0]],b=col[nb[k][1]];base+=pw[k]*col[k];
 m[k]=(a==b?(((1<<q)-1)^(1<<a)):((1<<a)|(1<<b)))&~(1<<col[k]);}
 for(int a=m[0];a;a&=a-1){int h=base+__builtin_ctz(a)*pw[4];
 for(int b=m[1];b;b&=b-1){int j=h+__builtin_ctz(b)*pw[5];
 for(int c=m[2];c;c&=c-1){int k=j+__builtin_ctz(c)*pw[6];
 for(int d=m[3];d;d&=d-1){int z=L[k+__builtin_ctz(d)*pw[7]];if(z<0)abort();S[z/8]|=1u<<(z%8);}}}}return;}
 int m=(1<<min(q,used+1))-1;
 for(int j=0;j<np[i];j++)m&=~(1<<col[pre[i][j]]);
 for(int j=0;j<nt[i];j++){auto [u,v]=ck[i][j];int a=col[u],b=col[v];
 if(a==b)m&=~(1<<a);else m&=(1<<a)|(1<<b);}
 for(;m;m&=m-1){int c=__builtin_ctz(m);col[ord[i]]=c;go(i+1,max(used,c+1));}
}
int main(int argc,char**argv){q=atoi(argv[1]);int M=atoi(argv[2]);pw[0]=1;
 for(int i=1;i<8;i++)pw[i]=pw[i-1]*q;L.resize(pw[7]*q);
 FILE*f=fopen(argv[3],"rb");if(!f||fread(L.data(),4,L.size(),f)!=L.size())return 2;
 while(scanf("%d",&n)==1){for(int i=0;i<n;i++)if(scanf("%d",g+i)!=1)return 3;int done=0;
 for(int i=0;i<n;i++){int best=-1,score=-1000;for(int v=0;v<n;v++)if(!(done>>v&1)){
 int s=12*__builtin_popcount(g[v]&done);for(int u=4;u<n;u++)if(g[u]>>v&1){
 int k=__builtin_popcount(g[u]&done);s+=k==2?22:k==1?3:0;}if(s>score){best=v;score=s;}}
 ord[i]=best;pii[best]=i;done|=1<<best;np[i]=nt[i]=0;}
 for(int v=0;v<n;v++){vector<int>a;for(int u=0;u<n;u++)if(g[v]>>u&1){
 a.push_back(u);if(pii[u]<pii[v])pre[pii[v]][np[pii[v]]++]=u;}
 if(v<4){for(int j=0;j<2;j++)nb[v][j]=a.at(j);}
 else{sort(a.begin(),a.end(),[](int u,int w){return pii[u]<pii[w];});
 int j=pii[a[2]];ck[j][nt[j]++]={a[0],a[1]};}}
 S.assign((M+7)/8,0);go(0,0);fwrite(S.data(),1,S.size(),stdout);}
}"""
R={};C={};CM={};Pats={};DT={};States={}
types=sorted({norm(t) for t in product(range(4),repeat=4) if t[0]!=t[1] and t[2]!=t[3]})
with tempfile.TemporaryDirectory() as td:
    W=Path(td);exe=W/"enum"
    subprocess.run(["c++","-x","c++","-std=c++17","-O3","-o",str(exe),"-"],input=src.encode(),check=True)
    data="".join(" ".join(map(str,(len(g),*g)))+"\n" for g in F).encode()
    for q in (4,5):
        S=States[q]=[s for s in product(range(q),repeat=4) if s[0]!=s[1] and s[2]!=s[3]]
        pats=Pats[q]=sorted({norm(s+t) for s in S for t in S})
        DT[q]=sum(1<<i for i,t in enumerate(pats) if t[:4]==t[4:])
        cm=CM[q]=[0]*49
        for j,t in enumerate(pats):
            cm[7*types.index(norm(t[:4]))+types.index(norm(t[4:]))]|=1<<j
        v=(1,3,4,6,0,2,5,7)
        raw=sorted({norm(tuple(t[i] for i in v)) for t in pats})
        ids={t:i for i,t in enumerate(raw)}
        lut=np.full(q**8,-1,dtype=np.int32)
        for k,r in enumerate(product(range(q),repeat=8)):
            t=r[::-1]
            if all(t[i]!=t[i+4] for i in range(4)):lut[k]=ids[norm(t)]
        lut.tofile(W/"lut")
        run=subprocess.run([str(exe),str(q),str(len(raw)),str(W/"lut")],input=data,capture_output=True,check=True)
        a=np.unpackbits(np.frombuffer(run.stdout,dtype=np.uint8).reshape(len(F),-1),axis=1,count=len(raw),bitorder="little")
        ar=[]
        for o in orders:
            k=tuple(v[a+o.index(i)] for a in (0,4) for i in range(4))
            idx=[ids[norm(tuple(t[j] for j in k))] for t in pats]
            ar.extend(map(integer,pack(a[:,idx])))
        R[q]=ar
        C[q]={a:sum(1<<j for j,m in enumerate(cm) if a&m) for a in set(ar)}
rep={pair:i for i,pair in enumerate(zip(R[4],R[5])) if pair[1]}
assert len(rep)==32758
def detail(i):
    o,j=divmod(i,len(F));return F[j],orders[o]
'''
print("SETUP",base64.b85encode(zlib.compress(setup.encode(),9)).decode(),flush=True)
T=time.monotonic()
exec(setup)
from functools import lru_cache

# For each 5-type transition s->t retain the inclusion-minimal 4-type
# relations of words that realise it. An analogous antichain for lengths
# >=h, rather than >=0, gives stronger conditions on the rest of a ring.
def minima(it):
    m=[]
    for a in sorted(set(it),key=lambda x:(x.bit_count(),x)):
        if not any(c&a==c for c in m):m.append(a)
    return tuple(m)
def transp(m):
    return sum(1<<(7*(k%7)+k//7) for k in bits(m))
@lru_cache(None)
def im(a):
    w=[(a>>(7*i))&127 for i in range(7)]
    r=[0]*128
    for m in range(1,128):r[m]=r[m&(m-1)]|w[(m&-m).bit_length()-1]
    return r
@lru_cache(maxsize=131072)
def mul(m,a):
    r=im(a)
    return (r[m&127] | r[(m>>7)&127]<<7 | r[(m>>14)&127]<<14 |
            r[(m>>21)&127]<<21 | r[(m>>28)&127]<<28 |
            r[(m>>35)&127]<<35 | r[m>>42]<<42)
def contexts(letters,h):
    g=set((C[4][a],C[5][b]) for a,b in letters)
    single=[minima(a for a,b in g if b>>k&1) for k in range(49)]
    step=[[(k%7,a) for k in range(s*7,s*7+7) for a in single[k]] for s in range(7)]
    out=[]
    for s in range(7):
        front=[(sum(1<<(8*i) for i in range(7)),) if j==s else () for j in range(7)]
        for _ in range(h):
            nxt=[set() for _ in range(7)]
            for t,row in enumerate(front):
                for u,a in step[t]:nxt[u].update(mul(m,a) for m in row)
            front=[minima(v) for v in nxt]
        ac=[set(row) for row in front]
        queue=deque((t,m) for t,row in enumerate(front) for m in row)
        while queue:
            t,m=queue.popleft()
            if m not in ac[t]:continue
            for u,a in step[t]:
                v=mul(m,a)
                row=ac[u]
                if v in row or any(x&v==x for x in row):continue
                row.difference_update([x for x in row if x&v==v])
                row.add(v);queue.append((u,v))
        out.extend(ac)
    return out
full4={a:sum(1<<k for k,m in enumerate(CM[4]) if a&m==m) for a in C[4]}
def ctx_need(ctx):
    # A full block of a letter closes a four-walk whenever the complementary
    # context allows the reverse type pair: lift a single context walk,
    # then join its two concrete endpoints using that block.
    return {b:minima(transp(m) for k in bits(b)
                     for m in ctx[7*(k%7)+k//7]) for b in set(C[5].values())}
def filt(letters,h):
    ctx=contexts(letters,h)
    needs=ctx_need(ctx)
    keep=[(a,b) for a,b in letters if any(not (m&full4[a]) for m in needs[C[5][b]])]
    print("minimum context length",h,"alphabet",len(letters),
          "type context minima",sum(map(len,ctx)),
          "possibly bad letters",len(keep),"distinct possibly bad four-relations",
          len({a for a,b in keep}),"elapsed",round(time.monotonic()-T,1),flush=True)
    return keep,ctx
allpairs=list(rep)
print("zero saturated blocks",sum(full4[a]==0 for a,b in rep),
      "completely saturated letters",sum(full4[a]==C[4][a] for a,b in rep),flush=True)
for h in (1,2,3):
    K,ctx=filt(allpairs,h)
letters=K
for i in range(12):
    if not letters:break
    smaller,ctx=filt(letters,3)
    if len(letters)==len(smaller):break
    letters=smaller
if letters:
    print("Core by fragment order",Counter(len(F[rep[x]%len(F)]) for x in letters),
          "by full-block count",Counter(full4[a].bit_count() for a,b in letters),flush=True)
    print("Core examples",[(detail(rep[a,b]),a.bit_count(),hex(full4[a])) for a,b in
                          sorted(letters,key=lambda x:x[0].bit_count())[:3]],flush=True)
    print("Number of grouped signatures (nonempty, full, five-types)",
          len({(C[4][a],full4[a],C[5][b]) for a,b in letters}),flush=True)
```
