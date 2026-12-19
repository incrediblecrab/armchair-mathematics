```python
from itertools import product, permutations, combinations
from pathlib import Path
from collections import Counter
import base64, zlib, tempfile, subprocess, time, struct
import numpy as np

T=time.monotonic()
parentbuf=zlib.decompress(base64.b85decode(r"""c-n22y>1gh5XWct=8m~zi4My`kje@MSt!Lu;sGoxAd||;69A%cnMbftKvtB(LKKu1qHvi<FsWSn5qK14_HrM)8%0r+`Q6NaKK2U_;0Zj2N01%B3A}(;@EQ)Qf8^(Ye@OoM%fDxE4L{*aZ8(QF@B?nThHJQkV|ZH`KEONp?Y_9I4Cn9(zVkO?C@L3~e1;2lz+|bHs$={CeKpim-`G<>;Z%=8V_##kfn6K(4s_CI^Bgv<aiYHJz8<PyFt3eIRiW=-=!90PW1Q$eaH^Ktw#GNm(^u-0zg+u9OfcEOKj<3Om6klW?U!eqQk8t;egXwciTl2FcSh%KTlW+0^dZQX+tzr_U+Uxr<jb{hG#vG|jVZ>j%IIMm^8<W?BPDrGozc`?(&i5S$VfBF%e>5DV91n7nRtL(sCJCXBJgm%#U(|d7~oV>zM_W!ky&X^W1?gtn^?mEJ&H9Pz)`Gm4<6DOD$M4vq{xGTnS*$&v=20<8<;-ep)niL4j7~%Fe5H;rNU4s9!uIom=$8d0B5{Ny8x?2O1TZhE5HTXpg;jg1?9I81Cp8BAS>j`d3i4>(vV(FIo&7}r<*JpTs{DDN%s;$4XXCPr5VP6M{CtA@{mxe)qCgwZK^FQp)7{LEx22-+5^@8-9hBRAl>n3J&z;oQ5|YUgUkn5b$1VgBm}OzGqv_Z)f!PKOsnn&p)R0qNtutc5V)3<#TGqK&wNGj$oIIP$BY)9IGgL4k0Vf2-R)>ha6;|`cUg7nn4r$xna69lEC#6u`ps4gJo?R!^1wu~hT9)r9SqQklcehbo%V@0j-Rfa?rt&gc~zQ0(P%V)M_cA=3IU(UWOy2RQ%3{1yF6G508cO%jgPvSc>|1S{DTl=Sct|)wN@c8qQM?rP;Y}W9TZ-H^*)z6nwGdw=@rRg$-QltPXlNahteq)+(eYheUPySYgn#)oQ8l`yH$|~FP~I4+M0ZE0o*H#p*Ytqm0PZS>$M~iFyi}p+a0aDqum~4>2Brjo_6yXm~pYlx<E<WN4TYN9s^!*tPq5f>zVJ5u~`%is4jC6FMaXqLYGk157pfCXv0u)+si@5W+RU?<6Z8Ee6EW|lWqslz-;v*2|*@J?}*FWt*7MiFz9OBKMS~ysb5D8Fy(cK>$X?*BhM(?q<gSP`Oh;rUOb1B#nCyug!lZ)Jmh!Y9R34wQD4R"""))
def bits(x):
    while x:
        b=x&-x;yield b.bit_length()-1;x^=b
def canon(g):
    p=sum(1<<v for v,x in enumerate(g) if x.bit_count()==2)
    def go(cs):
        while True:
            new=[]
            for c in cs:
                groups={}
                for v in bits(c):
                    k=tuple((g[v]&d).bit_count() for d in cs)
                    groups[k]=groups.get(k,0)|1<<v
                new.extend(groups[k] for k in sorted(groups))
            if len(new)==len(cs):break
            cs=new
        if len(cs)==len(g):
            o=[x.bit_length()-1 for x in cs]
            return tuple(sum(1<<j for j,w in enumerate(o) if g[v]>>w&1) for v in o)
        _,j=min((d.bit_count(),j) for j,d in enumerate(cs) if d&(d-1))
        d=cs[j]
        return min(go(cs[:j]+[1<<v,d^(1<<v)]+cs[j+1:]) for v in bits(d))
    return go([d for d in (p,((1<<len(g))-1)^p) if d])
Fset=set();k=0
while k<len(parentbuf):
    n=parentbuf[k];k+=1
    g=struct.unpack_from("<"+"H"*n,parentbuf,k);k+=2*n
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
        if m.bit_count()==n:Fset.add(canon(f))
F=sorted(Fset,key=lambda x:(len(x),x))
assert len(F)==2122
def norm(t):
    d={};return tuple(d.setdefault(v,len(d)) for v in t)
orders=list(permutations(range(4)))

src=r'''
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
}'''
R={};ix={};root={};S={}
with tempfile.TemporaryDirectory() as td:
    W=Path(td);exe=W/"enum"
    subprocess.run(["c++","-x","c++","-std=c++17","-O3","-o",str(exe),"-"],input=src.encode(),check=True)
    data="".join(" ".join(map(str,(len(g),*g)))+"\n" for g in F).encode()
    for q in (4,5):
        S[q]=[s for s in product(range(q),repeat=4) if s[0]!=s[1] and s[2]!=s[3]]
        pats=sorted({norm(s+t) for s in S[q] for t in S[q]})
        pid={t:i for i,t in enumerate(pats)}
        ix[q]=np.array([[pid[norm(s+t)] for t in S[q]] for s in S[q]],dtype=np.uint16)
        root[q]=np.array([j for j,t in enumerate(S[q]) if t==norm(t)],dtype=np.uint16)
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
            ar.extend(int.from_bytes(x.tobytes(),"little") for x in np.packbits(a[:,idx],axis=1,bitorder="little"))
        R[q]=ar
rep={pair:i for i,pair in enumerate(zip(R[4],R[5])) if pair[1]}
A=sorted({a for a,b in rep if b})
assert len(A)==31954

# Hierarchical exact covering of all ordered triples. At a tree node store
# the bitwise INTERSECTION of the four-relations of all descendant letters.
# A labelled loop in three intersection matrices certifies an entire box.
# Split otherwise. Hence even partial counts below are exact certificates of
# coverage, without extrapolating from representative words.
nodes=[]
def tree(V):
    if len(V)==1:
        nodes.append((-1,-1,1,V[0],A[V[0]]))
        return len(nodes)-1
    # Farthest-pivot clustering keeps common boundary patterns in each child.
    p=A[V[0]]
    far=max(V,key=lambda i:(A[i]^p).bit_count())
    p=A[far]
    near=max(V,key=lambda i:(A[i]^p).bit_count())
    q=A[near]
    delta=p^q
    V.sort(key=lambda i:((A[i]^p)&delta).bit_count())
    cut=len(V)//2
    l=tree(V[:cut]);r=tree(V[cut:])
    nodes.append((l,r,len(V),-1,nodes[l][4]&nodes[r][4]))
    return len(nodes)-1
rt=tree(list(range(len(A))))
# Only materialise three short rows per node and colour orbit at a time:
# a masked middle row is tested by indexing its orbit mask directly.
cover=r'''
#include <bits/stdc++.h>
using namespace std;using U=uint64_t;
struct Node {int l,r,n,id;U sig[14],out[7][3]{},in[7][3]{};int wt=0;};
vector<Node> v;uint16_t ix[144][144],root[7];long long boxes=0,covered=0,fail=0,leafbad=0;int samples=0;
inline bool bit(const U*s,unsigned x){return (s[x>>6]>>(x&63))&1;}
inline bool loop(int a,int b,int c){
 auto &x=v[a],&y=v[b],&z=v[c];
 if(!x.wt||!y.wt||!z.wt)return false;
 for(int s=0;s<7;s++){
  const U *to=x.out[s],*from=z.in[s];
  if(!(from[0]|from[1]|from[2]))continue;
  for(int j=0;j<3;j++)for(U u=to[j];u;u&=u-1){
   auto row=ix[64*j+__builtin_ctzll(u)];
   for(int k=0;k<3;k++)for(U w=from[k];w;w&=w-1)
    if(bit(y.sig,row[64*k+__builtin_ctzll(w)]))return true;
  }
 }
 return false;
}
void solve(int a,int b,int c){
 boxes++;
 if((boxes&16777215)==0)cerr<<"progress boxes "<<boxes<<" accepted "<<covered<<" failed "<<fail<<endl;
 // For searches that reach the time cap, emit the concrete failures first.
 if(loop(a,b,c)){covered+=1LL*v[a].n*v[b].n*v[c].n;return;}
 if(v[a].n==1 && v[b].n==1 && v[c].n==1){
  fail++;if(samples++<24)cout<<"F "<<v[a].id<<" "<<v[b].id<<" "<<v[c].id<<endl;return;
 }
 if(v[a].n>=v[b].n && v[a].n>=v[c].n){
  solve(v[a].l,b,c);solve(v[a].r,b,c);
 }else if(v[b].n>=v[c].n){
  solve(a,v[b].l,c);solve(a,v[b].r,c);
 }else{solve(a,b,v[c].l);solve(a,b,v[c].r);}
}
int main(int argc,char**argv){
 FILE*f=fopen(argv[1],"rb");int n;
 if(!f||fread(ix,sizeof(ix),1,f)!=1||fread(root,sizeof(root),1,f)!=1||fread(&n,4,1,f)!=1)return 2;
 v.resize(n);for(auto& x:v){
  if(fread(&x.l,4,4,f)!=4||fread(x.sig,8,14,f)!=14)return 3;
  for(U w:x.sig)x.wt+=__builtin_popcountll(w);
  for(int i=0;i<7;i++)for(int j=0;j<144;j++){
   if(bit(x.sig,ix[root[i]][j]))x.out[i][j/64]|=U(1)<<(j%64);
   if(bit(x.sig,ix[j][root[i]]))x.in[i][j/64]|=U(1)<<(j%64);
  }
 }
 solve(n-1,n-1,n-1);
 cout<<"DONE "<<boxes<<" "<<covered<<" "<<fail<<endl;
 return covered+fail!=1LL*v.back().n*v.back().n*v.back().n;
}
'''
print("Four-relation leaves",len(A),"total ordered triples",len(A)**3,
      "intersection bits at root",nodes[-1][4].bit_count(),"setup seconds",round(time.monotonic()-T,1),flush=True)
with tempfile.TemporaryDirectory() as td:
    W=Path(td);exe=W/"cover"
    with (W/"data").open("wb") as out:
        out.write(ix[4].tobytes()+root[4].tobytes()+struct.pack("<i",len(nodes)))
        for l,r,n,j,m in nodes:out.write(struct.pack("<4i",l,r,n,j)+m.to_bytes(112,"little"))
    subprocess.run(["c++","-x","c++","-std=c++17","-O3","-march=native","-o",str(exe),"-"],
                   input=cover.encode(),check=True)
    try:
        p=subprocess.run([str(exe),str(W/"data")],capture_output=True,timeout=185,check=True)
        lines=p.stdout.decode().splitlines()
        print("Coverage status",lines[-1],flush=True)
    except subprocess.TimeoutExpired as e:
        lines=(e.stdout or b"").decode().splitlines()
        print("Coverage incomplete at cap;",(e.stderr or b"").decode()[-650:],flush=True)

# For each concrete four-failure shown, test all genuine paired five letters.
# Initial states are concrete representatives of the seven simultaneous colour
# orbits; path endpoints must match without an independent relabelling.
by4={}
for a,b in rep:by4.setdefault(a,[]).append(b)
def mat(a,q):
    return np.unpackbits(np.frombuffer(a.to_bytes((int(ix[q].max())+8)//8,"little"),np.uint8),
                         bitorder="little")[ix[q]].astype(bool)
tested=0;hits=[]
for line in lines:
    if not line.startswith("F "):continue
    triple=[A[int(j)] for j in line.split()[1:]]
    for bs in product(*(by4[a] for a in triple)):
        tested+=1
        x,y,z=[mat(b,5) for b in bs]
        yes=any(y[np.ix_(x[s],z[:,s])].any() for s in root[5])
        if yes:
            ids=[rep[p] for p in zip(triple,bs)]
            hits.append([(F[i%len(F)],orders[i//len(F)]) for i in ids])
            break
    if hits:break
print("Four-failing representative triples printed",sum(s.startswith("F ") for s in lines),
      "paired five lifts tested",tested,"candidate pieces, if any",hits,
      "elapsed",round(time.monotonic()-T,1),flush=True)
```
