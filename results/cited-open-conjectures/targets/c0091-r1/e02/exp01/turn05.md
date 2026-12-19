```python
from itertools import product, permutations, combinations
from collections import defaultdict, Counter, deque
from pathlib import Path
import tempfile, subprocess, time, base64, zlib
import numpy as np

start = time.monotonic()
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b
def rel(g,o):
    h={v:1<<i for i,v in enumerate(o)}
    return tuple(sum(h[w] for w in bits(g[v])) for v in o)
def bfs(g):
    def go(o,m,i):
        if len(o)==len(g): yield rel(g,o); return
        nb=g[o[i]]&~m
        for z in permutations(bits(nb)): yield from go(o+z,m|nb,i+1)
    for r in range(len(g)):yield from go((r,),1<<r,0)
def parents(n):
    g=[0]*n
    seen=set()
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
parentdata=bytearray()
for n in (4,6,8,10,12,14):
    if n<14:P=parents(n)
    else:
        g=[0]*14
        for i in range(7):
            for d in (0,1,3):
                j=7+(i+d)%7;g[i]|=1<<j;g[j]|=1<<i
        P=[tuple(g)]
    types=set()
    for g in P:
        parentdata.extend(bytes([n]))
        parentdata.extend(b"".join(v.to_bytes(2,"little") for v in g))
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
            if m.bit_count()==n:types.add(canon(f))
    F.extend(sorted(types))
assert len(F)==2122
print("Parent reconstruction bytes (zlib/base85; n then n little-endian uint16 rows):",
      base64.b85encode(zlib.compress(parentdata,9)).decode(),flush=True)
def norm(t):
    d={}
    return tuple(d.setdefault(v,len(d)) for v in t)
def integer(x):return int.from_bytes(x.tobytes(),"little")
def pack(a):return np.packbits(a,axis=-1,bitorder="little")
orders=list(permutations(range(4)))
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
 for(int d=m[3];d;d&=d-1){int z=L[k+__builtin_ctz(d)*pw[7]];if(z<0)abort();S[z/8]|=1u<<(z%8);}}}}return;}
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
R={}; C={}; patterns={}; DT={}
types=sorted({norm(t) for t in product(range(4),repeat=4) if t[0]!=t[1] and t[2]!=t[3]})
with tempfile.TemporaryDirectory() as td:
    W=Path(td);exe=W/"enum"
    subprocess.run(["c++","-x","c++","-std=c++17","-O3","-o",str(exe),"-"],input=src.encode(),check=True)
    data="".join(" ".join(map(str,(len(g),*g)))+"\n" for g in F).encode()
    for q in (4,5):
        S=[s for s in product(range(q),repeat=4) if s[0]!=s[1] and s[2]!=s[3]]
        pats=patterns[q]=sorted({norm(s+t) for s in S for t in S})
        DT[q]=sum(1<<i for i,t in enumerate(pats) if t[:4]==t[4:])
        cm=[0]*49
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
groups=defaultdict(list)
for (a,b),i in rep.items():groups[C[4][a],C[5][b]].append(i)
L=sorted({a for a,b in groups},key=lambda a:(a.bit_count(),a))
def detail(i):
    o,j=divmod(i,len(F))
    return (F[j],orders[o])
print("Nonempty projected generator pairs",len(groups),"exceptional pairs by projection",
      [(str(hex(a)),str(hex(b)),len(v)) for (a,b),v in groups.items() if b&~a][:14],flush=True)

# Ignoring relative colour labels between the FIRST and LAST cut is exact
# for an OPEN path with specified endpoint types, by palette transitivity.
# For a closed word it relaxes the requirement that the labels themselves close.
# Search for ANY word whose five-type walk closes but whose four-type walk
# cannot close even under this relaxation.
minsteps=[[] for _ in range(7)]
for s in range(7):
    for t in range(7):
        k=1<<(7*s+t)
        chosen=[]
        for a in L:
            if not any(b&k for aa,b in groups if aa==a):continue
            if any(x&a==x for x in chosen):continue
            chosen.append(a)
            options=[i for (aa,b),v in groups.items() if aa==a and b&k for i in v]
            options.sort(key=lambda i:(len(F[i%len(F)]),i))
            minsteps[s].append((t,a,options))
print("Minimal type steps by five start",list(map(len,minsteps)),flush=True)
image={}
for a in L:
    w=[(a>>(7*i))&127 for i in range(7)]
    im=[0]*128
    for m in range(1,128):im[m]=im[m&(m-1)]|w[(m&-m).bit_length()-1]
    image[a]=im
diag=sum(1<<(8*i) for i in range(7))
def mul(m,im):
    return (im[m&127] | im[(m>>7)&127]<<7 | im[(m>>14)&127]<<14 |
            im[(m>>21)&127]<<21 | im[(m>>28)&127]<<28 |
            im[(m>>35)&127]<<35 | im[m>>42]<<42)
bad=[]
def explore(openpath):
    total=Counter()
    for s in range(7):
        initial=127 if openpath else diag
        ac=[{} for _ in range(7)]
        ac[s][initial]=()
        Q=deque([(s,initial,())])
        while Q:
            t,m,w=Q.popleft()
            if m not in ac[t]:continue
            total["expanded"]+=1
            for j,(u,a,opt) in enumerate(minsteps[t]):
                v=image[a][m] if openpath else mul(m,image[a])
                if (openpath and not v) or (not openpath and u==s and not v&diag):
                    if len(bad)<200:bad.append((openpath,s,w+((t,j),),u,v))
                    total["relaxed discrepancies"]+=1
                layer=ac[u]
                if v in layer or any(x&v==x for x in layer):continue
                for x in [x for x in layer if x&v==v]:del layer[x]
                nw=w+((t,j),)
                layer[v]=nw;Q.append((u,v,nw))
        total["final antichain"]+=sum(map(len,ac))
        total["max retained length"]=max(total["max retained length"],
                                         max(len(w) for layer in ac for w in layer.values()))
    print("open inclusion" if openpath else "cyclic TYPE inclusion",
          dict(total),"elapsed",round(time.monotonic()-start,1),flush=True)
explore(True)
explore(False)
print("First relaxed discrepancy lengths",Counter((o,len(w)) for o,s,w,u,m in bad),flush=True)

# If a type obstruction was found, try actual fragments and certify on the
# reconstructed graph, not on the projected matrices. For an open obstruction
# append a bridge fragment permitting a return type walk.
from pysat.solvers import Glucose3
def ring(ids):
    E=[];ends=[];k=0
    for i in ids:
        f,o=detail(i)
        E.extend((k+v,k+w) for v,row in enumerate(f) for w in bits(row) if v<w)
        ends.append(tuple(k+s for s in o));k+=len(f)
    for i,o in enumerate(ends):
        nxt=ends[(i+1)%len(ids)]
        E.extend((o[2+j],nxt[j]) for j in range(2))
    E=[tuple(sorted(e)) for e in E]
    if len(set(E))!=len(E) or any(v==w for v,w in E):return None
    nb=[[] for _ in range(k)]
    for u,v in E:nb[u].append(v);nb[v].append(u)
    assert all(len(r)==3 for r in nb)
    return nb,E
def cnf(nb,E,q):
    X=lambda v,c:1+q*v+c
    cl=[]
    for v in range(len(nb)):
        cl.append([X(v,c) for c in range(q)])
        cl.extend([-X(v,a),-X(v,b)] for a,b in combinations(range(q),2))
    for u,v in E:cl.extend([-X(u,a),-X(v,a)] for a in range(q))
    for u,v,w in nb:
        cl.extend([-X(u,a),-X(v,a),-X(w,a)] for a in range(q))
        cl.extend([-X(u,a),-X(v,b),-X(w,c)] for a,b,c in permutations(range(q),3))
    return cl
def check(ids):
    g=ring(ids)
    if not g:return False
    nb,E=g
    with Glucose3(bootstrap_with=cnf(nb,E,5)) as so:
        if not so.solve():return False
        model=set(so.get_model())
        col=[next(c for c in range(5) if 1+v*5+c in model) for v in range(len(nb))]
    assert all(col[u]!=col[v] for u,v in E) and all(len({col[w] for w in r})==2 for r in nb)
    with Glucose3(bootstrap_with=cnf(nb,E,4),with_proof=True) as so:
        if so.solve():return False
        pr=so.get_proof()
    print("EXACT HIT pieces",list(map(detail,ids)),"colouring",col,"order",len(nb),
          "four-CNF clauses",len(cnf(nb,E,4)),"proof lines",len(pr),flush=True)
    return True
import random
rng=random.Random(7141)
found=False;tested=set()
for op,s,w,u,m in sorted(bad,key=lambda z:len(z[2])):
    opts=[minsteps[t][j][2] for t,j in w]
    if op:
        k=1<<(7*u+s)
        opts.append([v[0] for (a,b),v in groups.items() if b&k])
    if not all(opts):continue
    for attempt in range(6):
        ids=tuple(v[0] if not attempt else rng.choice(v) for v in opts)
        for repeat in (1,2,3,4,5,6):
            w2=ids*repeat
            if w2 in tested:continue
            tested.add(w2)
            if check(w2):found=True;break
        if found:break
    if found or time.monotonic()-start>210:break
print("Concrete lifts attempted",len(tested),"hit",found,flush=True)
```
