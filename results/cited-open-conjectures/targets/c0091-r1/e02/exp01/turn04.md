```python
from itertools import permutations, combinations, product
from collections import Counter
import numpy as np
import subprocess, tempfile, time
from pathlib import Path
T=time.monotonic()
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b
def rel(g,o):
    h={v:1<<i for i,v in enumerate(o)}
    return tuple(sum(h[w] for w in bits(g[v])) for v in o)
def bfs(g):
    def go(o,m,i):
        if len(o)==len(g):
            yield rel(g,o)
        else:
            a=g[o[i]]&~m
            for z in permutations(bits(a)): yield from go(o+z,m|a,i+1)
    for r in range(len(g)): yield from go((r,),1<<r,0)
def parents(n):
    g=[0]*n
    seen=set()
    def go(i,k):
        if i==k:
            if k==n and tuple(g) not in seen:
                t=tuple(g); seen.update(bfs(t)); yield t
            return
        d=3-g[i].bit_count()
        av=[j for j in range(i+1,k) if g[j].bit_count()<3]
        for j in range(max(0,k+d-n),min(d,len(av))+1):
            end=k+d-j
            for old in combinations(av,j):
                ns=old+tuple(range(k,end)); m=sum(1<<v for v in ns)
                g[i]^=m
                for v in ns:g[v]^=1<<i
                yield from go(i+1,end)
                for v in ns:g[v]^=1<<i
                g[i]^=m
    return list(go(0,1))
def canon(g):
    p=sum(1<<v for v,r in enumerate(g) if r.bit_count()==2)
    def r(cells):
        while True:
            new=[]
            for c in cells:
                ds={}
                for v in bits(c):
                    k=tuple((g[v]&d).bit_count() for d in cells)
                    ds[k]=ds.get(k,0)|(1<<v)
                new.extend(ds[k] for k in sorted(ds))
            if len(new)==len(cells):break
            cells=new
        if len(cells)==len(g):return rel(g,[d.bit_length()-1 for d in cells])
        _,j=min((d.bit_count(),j) for j,d in enumerate(cells) if d&(d-1))
        d=cells[j]
        return min(r(cells[:j]+[1<<v,d^(1<<v)]+cells[j+1:]) for v in bits(d))
    return r([v for v in (p,((1<<len(g))-1)^p) if v])
def census():
    F=[]
    for n in (4,6,8,10,12,14):
        if n<14:P=parents(n)
        else:
            g=[0]*14
            for i in range(7):
                for d in (0,1,3):
                    j=7+(i+d)%7;g[i]|=1<<j;g[j]|=1<<i
            P=[tuple(g)]
        s=set()
        for g in P:
            E=[(i,j) for i in range(n) for j in bits(g[i]) if j>i]
            for (a,b),(c,d) in combinations(E,2):
                if len({a,b,c,d})<4:continue
                h=list(g)
                for u,v in ((a,b),(c,d)):h[u]^=1<<v;h[v]^=1<<u
                m=fr=1
                while fr:
                    nb=0
                    for v in bits(fr):nb|=h[v]
                    fr=nb&~m;m|=fr
                if m.bit_count()==n:s.add(canon(h))
        F.extend(sorted(s))
    assert len(F)==2122
    return F
F=census(); orders=list(permutations(range(4)))
def norm(t):
    h={}
    return tuple(h.setdefault(x,len(h)) for x in t)
def integer(x):return int.from_bytes(x.tobytes(),"little")
def pack(a):return np.packbits(a,axis=-1,bitorder="little")
src=r'''
#include <bits/stdc++.h>
using namespace std;
int n,q,g[16],ord[16],posi[16],col[16],pw[8],nb[4][2],np[16],pre[16][3],nt[16];
pair<int,int> chk[16][3];vector<int32_t>L;vector<unsigned char>S;
void go(int i,int used){
 if(i==n){
 int m[4],base=0;
 for(int k=0;k<4;k++){int a=col[nb[k][0]],b=col[nb[k][1]];base+=pw[k]*col[k];
 m[k]=(a==b?(((1<<q)-1)^(1<<a)):((1<<a)|(1<<b)))&~(1<<col[k]);}
 for(int a=m[0];a;a&=a-1){int h=base+__builtin_ctz(a)*pw[4];
 for(int b=m[1];b;b&=b-1){int j=h+__builtin_ctz(b)*pw[5];
 for(int c=m[2];c;c&=c-1){int k=j+__builtin_ctz(c)*pw[6];
 for(int d=m[3];d;d&=d-1){int z=L[k+__builtin_ctz(d)*pw[7]];S[z/8]|=1u<<(z%8);}}}}return;}
 int m=(1<<min(q,used+1))-1;
 for(int j=0;j<np[i];j++)m&=~(1<<col[pre[i][j]]);
 for(int j=0;j<nt[i];j++){auto [u,v]=chk[i][j];int a=col[u],b=col[v];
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
 ord[i]=best;posi[best]=i;done|=1<<best;np[i]=nt[i]=0;}
 for(int v=0;v<n;v++){vector<int>a;for(int u=0;u<n;u++)if(g[v]>>u&1){
 a.push_back(u);if(posi[u]<posi[v])pre[posi[v]][np[posi[v]]++]=u;}
 if(v<4){for(int j=0;j<2;j++)nb[v][j]=a.at(j);}
 else{sort(a.begin(),a.end(),[](int u,int w){return posi[u]<posi[w];});
 int j=posi[a[2]];chk[j][nt[j]++]={a[0],a[1]};}}
 S.assign((M+7)/8,0);go(0,0);fwrite(S.data(),1,S.size(),stdout);}
}'''
P={};R={};CM={};D={}
types=sorted({norm(s) for s in product(range(4),repeat=4) if s[0]!=s[1] and s[2]!=s[3]})
with tempfile.TemporaryDirectory() as td:
    W=Path(td)
    exe=W/"enum"
    subprocess.run(["c++","-x","c++","-std=c++17","-O3","-o",str(exe),"-"],input=src.encode(),check=True)
    data="".join(" ".join(map(str,(len(g),*g)))+"\n" for g in F).encode()
    for q in (4,5):
        S=[s for s in product(range(q),repeat=4) if s[0]!=s[1] and s[2]!=s[3]]
        pats=P[q]=sorted({norm(s+t) for s in S for t in S})
        CM[q]=[0]*49
        for j,t in enumerate(pats):CM[q][7*types.index(norm(t[:4]))+types.index(norm(t[4:]))]|=1<<j
        D[q]=sum(1<<j for j,t in enumerate(pats) if t[:4]==t[4:])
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
rep={x:i for i,x in enumerate(zip(R[4],R[5])) if x[1]}
assert len(rep)==32758
def coarse(x,q):return sum(1<<i for i,m in enumerate(CM[q]) if m&x)
def total(x,q):return sum(1<<i for i,m in enumerate(CM[q]) if m&x==m)
C4={a:coarse(a,4) for a,b in rep}
C5={b:coarse(b,5) for a,b in rep}
H4={a:total(a,4) for a in C4}
A=sorted(C4,key=lambda x:(x.bit_count(),x))
U={}
for a,b in rep:U[a]=U.get(a,0)|C5[b]
def antichain(A):
    out=[]
    for a in A:
        if not any(x&a==x for x in out):out.append(a)
    return out
M=antichain(A)
print("four-minimal regardless of five",len(M),"sizes",Counter(x.bit_count() for x in M),flush=True)
print("type index",types,"distinct projections",len(set(C4.values())),len(set(C5.values())),
      "distinct full-block signatures",len(set(H4.values())),
      "five exceeds four type projection in",sum(bool(C5[b]&~C4[a]) for a,b in rep),"pairs",flush=True)
mins=[]
for k in range(49):
    mins.append(antichain([a for a in A if U[a]>>k&1]))
uniq=sorted(set(x for row in mins for x in row),key=lambda x:(x.bit_count(),x))
print("type-conditioned minima",len(uniq),"by 5 step",np.array(list(map(len,mins))).reshape(7,7),flush=True)

# Search for a fixed deterministic projection of five-colour cut-state TYPES
# to four-colour TYPES that preserves nonempty blocks (a necessary diagnostic,
# not a certificate of a closed colouring).
allow=[]
for k in range(49):
    ok=(1<<49)-1
    for a in mins[k]:ok&=C4[a]
    allow.append(ok)
print("common nonempty blocks per five-type step",np.array([a.bit_count() for a in allow]).reshape(7,7),flush=True)
maps=[]
for h in product(range(7),repeat=7):
    if all((allow[7*i+j]>>(7*h[i]+h[j]))&1 for i in range(7) for j in range(7)):
        maps.append(h)
print("uniform type homomorphisms",len(maps),"examples",maps[:7],flush=True)

# Minimal possible single-letter *concrete* four-colour rows, conditional
# on the start state. Small lists here permit exact reachable-set antichains
# as an alternative to multiplying all 32,758 generator pairs.
S=[s for s in product(range(4),repeat=4) if s[0]!=s[1] and s[2]!=s[3]]
si={s:i for i,s in enumerate(S)}
pid={t:i for i,t in enumerate(P[4])}
rowids=np.array([[pid[norm(s+t)] for t in S] for s in types])
def unpack(V,m):
    b=b"".join(v.to_bytes((m+7)//8,"little") for v in V)
    return np.unpackbits(np.frombuffer(b,dtype=np.uint8).reshape(len(V),-1),axis=1,count=m,bitorder="little")
au=unpack(uniq,len(P[4]))
ix={x:i for i,x in enumerate(uniq)}
rows=[[integer(v) for v in pack(au[:,rr])] for rr in rowids]
for h in range(7):
    good=[]
    for i in range(7):
        nbad=sum(any(not rows[h][ix[a]] for a in mins[7*i+j]) for j in range(7))
        good.append(7-nbad)
    print("four-start type",h,"five end types with guaranteed nonzero row by five start",good)
print("elapsed",round(time.monotonic()-T,1),flush=True)

# Output portable reduced minima if small; five eligibility bits on each
# representative mark precisely the classes in which it was retained.
import zlib,base64
buf=b"".join(a.to_bytes(109,"little")+sum(1<<k for k,L in enumerate(mins) if a in L).to_bytes(7,"little") for a in uniq)
enc=base64.b85encode(zlib.compress(buf,9)).decode()
print("compressed conditioned core characters",len(enc))
if len(enc)<=8500:print("MIN",enc)
```
