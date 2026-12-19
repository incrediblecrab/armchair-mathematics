```python
from itertools import product, permutations, combinations
from pathlib import Path
from collections import Counter
import struct, subprocess, tempfile, time
import numpy as np

start=time.monotonic()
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
            return
        a=g[o[i]]&~m
        for z in permutations(bits(a)):yield from go(o+z,m|a,i+1)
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
    d={}
    return tuple(d.setdefault(v,len(d)) for v in t)
enum=r'''
#include <bits/stdc++.h>
using namespace std;
int n,q,g[16],ord[16],posi[16],col[16],pw[8],nb[4][2],np[16],pre[16][3],nt[16];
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
 ord[i]=best;posi[best]=i;done|=1<<best;np[i]=nt[i]=0;}
 for(int v=0;v<n;v++){vector<int>a;for(int u=0;u<n;u++)if(g[v]>>u&1){
 a.push_back(u);if(posi[u]<posi[v])pre[posi[v]][np[posi[v]]++]=u;}
 if(v<4){for(int j=0;j<2;j++)nb[v][j]=a.at(j);}
 else{sort(a.begin(),a.end(),[](int u,int w){return posi[u]<posi[w];});
 int j=posi[a[2]];ck[j][nt[j]++]={a[0],a[1]};}}
 S.assign((M+7)/8,0);go(0,0);fwrite(S.data(),1,S.size(),stdout);}
}'''
orders=list(permutations(range(4)))
S={};Pats={};IX={};roots={};R={}
def compile_cpp(src,path):
    subprocess.run(["c++","-x","c++","-std=c++17","-O3","-march=native","-o",str(path),"-"],
                   input=src.encode(),check=True)
with tempfile.TemporaryDirectory() as td:
    W=Path(td);compile_cpp(enum,W/"enum")
    data="".join(" ".join(map(str,(len(g),*g)))+"\n" for g in F).encode()
    for q in (4,5):
        S[q]=[s for s in product(range(q),repeat=4) if s[0]!=s[1] and s[2]!=s[3]]
        pats=Pats[q]=sorted({norm(s+t) for s in S[q] for t in S[q]})
        pi={t:i for i,t in enumerate(pats)}
        IX[q]=np.array([[pi[norm(s+t)] for t in S[q]] for s in S[q]],dtype="<u2")
        roots[q]=np.array([j for j,t in enumerate(S[q]) if t==norm(t)],dtype="<u2")
        coords=(1,3,4,6,0,2,5,7)
        raw=sorted({norm(tuple(t[i] for i in coords)) for t in pats})
        ids={t:i for i,t in enumerate(raw)}
        lut=np.full(q**8,-1,dtype=np.int32)
        for k,r in enumerate(product(range(q),repeat=8)):
            t=r[::-1]
            if all(t[i]!=t[i+4] for i in range(4)):lut[k]=ids[norm(t)]
        lut.tofile(W/"lut")
        run=subprocess.run([str(W/"enum"),str(q),str(len(raw)),str(W/"lut")],
                           input=data,capture_output=True,check=True)
        a=np.unpackbits(np.frombuffer(run.stdout,dtype=np.uint8).reshape(len(F),-1),
                        axis=1,count=len(raw),bitorder="little")
        rr=[]
        for o in orders:
            k=tuple(coords[h+o.index(i)] for h in (0,4) for i in range(4))
            idx=[ids[norm(tuple(t[j] for j in k))] for t in pats]
            rr.extend(int.from_bytes(x.tobytes(),"little") for x in
                      np.packbits(a[:,idx],axis=1,bitorder="little"))
        R[q]=rr
rep={p:i for i,p in enumerate(zip(R[4],R[5])) if p[1]}
A=sorted({a for a,b in rep},key=lambda x:(x.bit_count(),x))

# Cover by inclusion-minimal four-relations. The cover is disjoint as an
# assignment of letters to minima, not as a partition of their supports.
# Every positive four-trace on minima remains positive on any lift.
from array import array
mindom=r'''
#include <bits/stdc++.h>
using namespace std;using U=uint64_t;
struct M{U s[14];};
int main(){
 vector<M> m;M a;
 while(fread(&a,sizeof(a),1,stdin)==1){
  int i=0;for(;i<(int)m.size();i++){
   int j=0;for(;j<14;j++)if(m[i].s[j]&~a.s[j])break;
   if(j==14)break;
  }
  if(i==(int)m.size())m.push_back(a);
  fwrite(&i,4,1,stdout);
 }
}'''
with tempfile.TemporaryDirectory() as td:
    exe=Path(td)/"min";compile_cpp(mindom,exe)
    r=subprocess.run([str(exe)],input=b"".join(a.to_bytes(112,"little") for a in A),
                     capture_output=True,check=True)
bel=np.frombuffer(r.stdout,dtype="<i4")
M=[];bucket=[]
for a,j in zip(A,bel):
    if j==len(M):M.append(a);bucket.append([])
    assert M[j]&a==M[j]
    bucket[j].append(a)
assert len(M)==6384

# Pair the two fragment positions in a binary tree, but process the third
# symbol as a *set* throughout. Every middle state determines a rectangle
# out(s) x in(s) in which an arc of the third letter closes the cycle. An
# orbital witness removes all third symbols containing it, in one bitset AND.
nodes=[]
def tree(V):
    if len(V)==1:
        nodes.append((-1,-1,1,V[0],M[V[0]]))
        return len(nodes)-1
    p=M[V[0]]
    p=M[max(V,key=lambda i:(M[i]^p).bit_count())]
    q=M[max(V,key=lambda i:(M[i]^p).bit_count())]
    delta=p^q
    V.sort(key=lambda i:((M[i]^p)&delta).bit_count())
    mid=len(V)//2
    l=tree(V[:mid]);r=tree(V[mid:])
    nodes.append((l,r,len(V),-1,nodes[l][4]&nodes[r][4]))
    return len(nodes)-1
rt=tree(list(range(len(M))))
pidx={t:i for i,t in enumerate(Pats[4])}
tr=np.array([pidx[norm(t[4:]+t[:4])] for t in Pats[4]],dtype=int)
# For an orbit p, the concrete pair is (its canonical start, its printed
# final four labels), with no separate renaming of the final tuple.
stidx={s:i for i,s in enumerate(S[4])}
ridx={S[4][j]:i for i,j in enumerate(roots[4])}
orb=np.array([(ridx[t[:4]],stidx[t[4:]]) for t in Pats[4]],dtype="<u2")
ma=np.unpackbits(np.frombuffer(b"".join(x.to_bytes(109,"little") for x in M),
                               np.uint8).reshape(len(M),109),axis=1,
                 count=len(tr),bitorder="little")
presence=ma[:,tr].T
perm=np.argsort(-presence.sum(axis=1).astype(int),kind="stable")
nc=(len(M)+63)//64
packed=np.zeros((len(tr),nc*8),dtype=np.uint8)
p=np.packbits(presence[perm],axis=1,bitorder="little")
packed[:,:p.shape[1]]=p

cover=r'''
#include <bits/stdc++.h>
using namespace std;using U=uint64_t;
constexpr int K=100, P=868;
struct N{int l,r,n,id;U sig[14],out[7][3]{},row[144][3]{};int wt=0;};
struct Set{U b[K];};
vector<N> v;uint16_t ix[144][144],root[7],orb[P][2];U present[P][K];
long long visited=0,covered=0,fail=0;int ns;FILE*bad;
inline bool bit(const U*a,int k){return (a[k/64]>>(k%64))&1;}
void solve(int a,int b,const Set &pending,int cnt){
 ++visited;
 if((visited&4194303)==0)cerr<<"nodes "<<visited<<" proved "<<covered<<" exceptions "<<fail<<endl;
 const N &x=v[a],&y=v[b];Set z=pending;int n=cnt;
 if(x.wt&&y.wt){
  U path[7][3]{};
  for(int s=0;s<7;s++)for(int j=0;j<3;j++)
   for(U u=x.out[s][j];u;u&=u-1){
    const U*t=y.row[j*64+__builtin_ctzll(u)];
    for(int k=0;k<3;k++)path[s][k]|=t[k];
   }
  // With a sparse remaining set it is faster to test the few outstanding
  // third symbols directly, using the representative rows of the product.
  extern vector<array<array<U,3>,7>> rev;
  if(cnt<=128){
   n=0;
   for(int k=0;k<K;k++)for(U u=z.b[k];u;u&=u-1){
    int i=64*k+__builtin_ctzll(u);bool yes=false;
    for(int s=0;s<7&&!yes;s++)for(int j=0;j<3;j++)
     if(path[s][j]&rev[i][s][j]){yes=true;break;}
    if(yes)z.b[k]^=u&-u;else n++;
   }
  }else{
   for(int h=0;h<P;h++){
    int s=orb[h][0],j=orb[h][1];
    if(!bit(path[s],j))continue;
    U any=0;
    for(int k=0;k<K;k++){z.b[k]&=~present[h][k];any|=z.b[k];}
    if(!any){covered+=1LL*x.n*y.n*cnt;return;}
   }
   n=0;for(U u:z.b)n+=__builtin_popcountll(u);
  }
  covered+=1LL*x.n*y.n*(cnt-n);
  if(!n)return;
 }
 if(x.n==1&&y.n==1){
  for(int k=0;k<K;k++)for(U u=z.b[k];u;u&=u-1){
   int ids[3]={x.id,y.id,64*k+__builtin_ctzll(u)};
   if(fwrite(ids,4,3,bad)!=3)abort();
  }fail+=n;return;
 }
 if(!x.wt&&x.n>1&&(y.wt||x.n>=y.n) || x.n>1&&y.wt&&x.n>=y.n || y.n==1){
  solve(x.l,b,z,n);solve(x.r,b,z,n);
 }else{solve(a,y.l,z,n);solve(a,y.r,z,n);}
}
vector<array<array<U,3>,7>> rev;
int main(int argc,char**argv){
 FILE*f=fopen(argv[1],"rb");bad=fopen(argv[2],"wb");int nn;
 if(!f||!bad||fread(ix,sizeof(ix),1,f)!=1||fread(root,sizeof(root),1,f)!=1||
 fread(orb,sizeof(orb),1,f)!=1||fread(present,sizeof(present),1,f)!=1||
 fread(&nn,4,1,f)!=1||fread(&ns,4,1,f)!=1)return 2;
 v.resize(nn);rev.resize(ns);
 for(auto &x:v){
  if(fread(&x.l,4,4,f)!=4||fread(x.sig,8,14,f)!=14)return 3;
  for(U w:x.sig)x.wt+=__builtin_popcountll(w);
  if(!x.wt)continue;
  for(int i=0;i<144;i++)for(int j=0;j<144;j++)if(bit(x.sig,ix[i][j]))
   x.row[i][j/64]|=U(1)<<(j%64);
  for(int s=0;s<7;s++){
   memcpy(x.out[s],x.row[root[s]],24);
   if(x.n==1)for(int j=0;j<144;j++)if(bit(x.sig,ix[j][root[s]]))
    rev[x.id][s][j/64]|=U(1)<<(j%64);
  }
 }
 Set zz{};for(int i=0;i<ns;i++)zz.b[i/64]|=U(1)<<(i%64);
 solve(nn-1,nn-1,zz,ns);
 fclose(bad);
 cout<<"nodes "<<visited<<" positive "<<covered<<" four-negative "<<fail<<endl;
 return covered+fail!=1LL*ns*ns*ns;
}'''
print("Four-minimum alphabet",len(M),"ordered triples",len(M)**3,
      "full alphabet",len(A),"setup seconds",round(time.monotonic()-start,1),flush=True)
with tempfile.TemporaryDirectory() as td:
    W=Path(td);compile_cpp(cover,W/"cover")
    with (W/"data").open("wb") as o:
        o.write(IX[4].tobytes()+roots[4].tobytes()+orb[perm].tobytes()+packed.tobytes())
        o.write(struct.pack("<ii",len(nodes),len(M)))
        for l,r,n,j,m in nodes:o.write(struct.pack("<4i",l,r,n,j)+m.to_bytes(112,"little"))
    try:
        p=subprocess.run([str(W/"cover"),str(W/"data"),str(W/"bad")],
                         capture_output=True,check=True,timeout=170)
        print("Minimal triple census:",p.stdout.decode().strip(),flush=True)
        complete=True
    except subprocess.TimeoutExpired as e:
        print("Incomplete minimal census:",(e.stderr or b"").decode()[-400:],flush=True)
        complete=False
    data=(W/"bad").read_bytes()
    bad=np.frombuffer(data[:len(data)//12*12],dtype="<i4").reshape(-1,3).copy()

# Lift EVERY failing minimum triple to ALL actual ordered pairs of matrices
# assigned to its three buckets. A cyclic permutation of a word has the
# same two trace predicates, so canonical rotation is safe here.
by4={}
for a,b in rep:by4.setdefault(a,[]).append(b)
from functools import lru_cache
@lru_cache(maxsize=256)
def matrix(x,q):
    buf=x.to_bytes((len(Pats[q])+7)//8,"little")
    return np.unpackbits(np.frombuffer(buf,np.uint8),bitorder="little")[IX[q]].astype(bool)
def loops(x,y,z,q):
    a=matrix(x,q);b=matrix(y,q);c=matrix(z,q)
    return any(b[np.ix_(a[s],c[:,s])].any() for s in roots[q])
def orb3(w):return min(w,w[1:]+w[:1],w[2:]+w[:2])
orbs=sorted({orb3(tuple(map(int,w))) for w in bad})
size=sum(len(bucket[i])*len(bucket[j])*len(bucket[k])*(1 if i==j==k else 3)
         for i,j,k in orbs)
print("Exceptional minimum triples read",len(bad),"rotation orbits",len(orbs),
      "number of four-letter lifts before retest (ordered, except same-bucket rotations counted once)",
      size,flush=True)
sc=Counter();hit=None;done=0
for i,j,k in orbs:
    for x,y,z in product(bucket[i],bucket[j],bucket[k]):
        if not loops(x,y,z,4):
            sc["four-negative lifts tested"]+=1
            for b,d,f in product(by4[x],by4[y],by4[z]):
                sc["five lifts"]+=1
                if loops(b,d,f,5):
                    ids=[rep[p] for p in ((x,b),(y,d),(z,f))]
                    hit=[(F[h%len(F)],orders[h//len(F)]) for h in ids]
                    break
        if hit or time.monotonic()-start>275:break
    else:
        done+=1
        continue
    break
print("Minimum search complete",complete,"exceptional rotation orbits fully lifted",done,
      "of",len(orbs),"stats",dict(sc),"exact transfer hit",hit,
      "seconds",round(time.monotonic()-start,1),flush=True)
```
