```python
from itertools import permutations, product, combinations
from collections import Counter
from pathlib import Path
import tempfile, subprocess, struct, time
import numpy as np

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
            return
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
    d={}
    return tuple(d.setdefault(v,len(d)) for v in t)
def cc(src,out):
    subprocess.run(["c++","-x","c++","-std=c++17","-O3","-march=native","-o",str(out),"-"],
                   input=src.encode(),check=True)
enum=r'''
#include <bits/stdc++.h>
using namespace std;
int n,g[16],ord[16],posi[16],col[16],nb[4][2],np[16],pre[16][3],nt[16];
pair<int,int> ck[16][3];int16_t L[65536];unsigned char sig[109];
void go(int i,int used){
 if(i==n){
 int m[4],base=0;
 for(int k=0;k<4;k++){int a=col[nb[k][0]],b=col[nb[k][1]];base|=col[k]<<(2*k);
 m[k]=(a==b?(15^(1<<a)):((1<<a)|(1<<b)))&~(1<<col[k]);}
 for(int a=m[0];a;a&=a-1)for(int b=m[1];b;b&=b-1)
 for(int c=m[2];c;c&=c-1)for(int d=m[3];d;d&=d-1){
 int z=L[base|__builtin_ctz(a)<<8|__builtin_ctz(b)<<10|__builtin_ctz(c)<<12|__builtin_ctz(d)<<14];
 if(z<0)abort();sig[z/8]|=1<<(z%8);}return;}
 int m=(1<<min(4,used+1))-1;
 for(int j=0;j<np[i];j++)m&=~(1<<col[pre[i][j]]);
 for(int j=0;j<nt[i];j++){auto [u,v]=ck[i][j];int a=col[u],b=col[v];
 if(a==b)m&=~(1<<a);else m&=(1<<a)|(1<<b);}
 for(;m;m&=m-1){int c=__builtin_ctz(m);col[ord[i]]=c;go(i+1,max(used,c+1));}
}
int main(int argc,char**argv){
 FILE*f=fopen(argv[1],"rb");if(!f||fread(L,sizeof(L),1,f)!=1)return 2;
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
 memset(sig,0,sizeof(sig));go(0,0);fwrite(sig,1,sizeof(sig),stdout);}
}'''
S=[s for s in product(range(4),repeat=4) if s[0]!=s[1] and s[2]!=s[3]]
pats=sorted({norm(s+t) for s in S for t in S})
pid={t:i for i,t in enumerate(pats)}
ix=np.array([[pid[norm(s+t)] for t in S] for s in S],dtype="<u2")
root=np.array([i for i,t in enumerate(S) if t==norm(t)],dtype="<u2")
o4=list(permutations(range(4)))
with tempfile.TemporaryDirectory() as td:
    W=Path(td);cc(enum,W/"enum")
    coord=(1,3,4,6,0,2,5,7)
    raw=sorted({norm(tuple(t[i] for i in coord)) for t in pats})
    ids={t:i for i,t in enumerate(raw)}
    lut=np.full(65536,-1,dtype="<i2")
    for k,r in enumerate(product(range(4),repeat=8)):
        t=r[::-1]
        if all(t[i]!=t[i+4] for i in range(4)):lut[k]=ids[norm(t)]
    lut.tofile(W/"lut")
    data="".join(" ".join(map(str,(len(g),*g)))+"\n" for g in F).encode()
    run=subprocess.run([str(W/"enum"),str(W/"lut")],input=data,capture_output=True,check=True)
    a=np.unpackbits(np.frombuffer(run.stdout,np.uint8).reshape(len(F),109),axis=1,count=868,bitorder="little")
    rep={}
    for o in o4:
        k=tuple(coord[h+o.index(i)] for h in (0,4) for i in range(4))
        idx=[ids[norm(tuple(t[j] for j in k))] for t in pats]
        for j,r in enumerate(np.packbits(a[:,idx],axis=1,bitorder="little")):
            v=int.from_bytes(r.tobytes(),"little")
            if v:rep.setdefault(v,(j,o))
A=sorted(rep,key=lambda a:(a.bit_count(),a))
M=[]
for a in A:
    if not any(x&a==x for x in M):M.append(a)
assert (len(A),len(M))==(31954,6384)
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

# Attempt an inductive reduction: replace any adjacent pair by a *contained*
# four-letter relation. If some pairs cannot reduce, keep their exact products
# instead, inclusion-minimise these, and test whether a longer negative word
# is possible. No approximation in either direction is called a colouring.
test=r'''
#include <bits/stdc++.h>
using namespace std;using U=uint64_t;
struct Rows{U w[21]{};
 bool sub(const Rows&y)const{for(int j=0;j<21;j++)if(w[j]&~y.w[j])return false;return true;}
 bool operator==(const Rows&y)const{return !memcmp(w,y.w,sizeof(w));}
};
struct Hash{size_t operator()(const Rows &r)const{U h=0x9e3779b9;for(U x:r.w)h=(h^(x+(h>>23)))*0xbf58476d1ce4e5b9ull;return h;}};
struct Node{int l,r,n,id;U sig[14],mat[144][3]{};Rows rows;};
vector<Node> v;vector<int> leaf;vector<Rows> minrow;
unordered_map<Rows,pair<int,int>,Hash> residual;unordered_map<Rows,int,Hash> memo;
uint16_t ix[144][144],root[7];long long yes=0,no=0,probes=0;int ns;
Rows mul(const Rows&a,const U b[144][3]){
 Rows y;
 for(int s=0;s<7;s++)for(int k=0;k<3;k++)for(U u=a.w[s*3+k];u;u&=u-1){
  const U*z=b[64*k+__builtin_ctzll(u)];for(int j=0;j<3;j++)y.w[3*s+j]|=z[j];}
 return y;
}
int witness(const Rows&y){
 auto it=memo.find(y);if(it!=memo.end())return it->second;
 int w=-1;
 for(int i=0;i<ns;i++)if(minrow[i].sub(y)){w=i;break;}
 if(memo.size()<800000)memo.emplace(y,w);
 return w;
}
void solve(int a,int b){
 probes++;auto &x=v[a],&y=v[b];Rows z=mul(x.rows,y.mat);
 if(witness(z)>=0){yes+=1LL*x.n*y.n;return;}
 if(x.n==1&&y.n==1){no++;residual.emplace(z,make_pair(x.id,y.id));return;}
 if(x.n>=y.n){solve(x.l,b);solve(x.r,b);}else{solve(a,y.l);solve(a,y.r);}
}
int main(int argc,char**argv){
 FILE*f=fopen(argv[1],"rb");int nn;if(!f||fread(ix,sizeof(ix),1,f)!=1||
 fread(root,sizeof(root),1,f)!=1||fread(&nn,4,1,f)!=1||fread(&ns,4,1,f)!=1)return 2;
 v.resize(nn);leaf.resize(ns);minrow.resize(ns);
 for(int z=0;z<nn;z++){auto &x=v[z];
 if(fread(&x.l,4,4,f)!=4||fread(x.sig,8,14,f)!=14)return 3;
 for(int i=0;i<144;i++)for(int j=0;j<144;j++){
 int k=ix[i][j];if((x.sig[k/64]>>(k%64))&1)x.mat[i][j/64]|=U(1)<<(j%64);}
 for(int i=0;i<7;i++)memcpy(x.rows.w+3*i,x.mat[root[i]],24);
 if(x.n==1){leaf[x.id]=z;minrow[x.id]=x.rows;}
 }
 solve(nn-1,nn-1);
 cout<<"Product reduction: boxes "<<probes<<" covered "<<yes<<" not-covered "<<no
 <<" distinct exact residual products "<<residual.size()<<" cache "<<memo.size()<<endl;
 if(yes+no!=1LL*ns*ns)return 4;
 vector<pair<Rows,pair<int,int>>> rr(residual.begin(),residual.end());
 auto weight=[](const Rows&r){int t=0;for(U x:r.w)t+=__builtin_popcountll(x);return t;};
 sort(rr.begin(),rr.end(),[&](const auto&a,const auto&b){return weight(a.first)<weight(b.first);});
 vector<int> keep;
 for(int i=0;i<(int)rr.size();i++){bool dom=false;for(int j:keep)if(rr[j].first.sub(rr[i].first)){dom=true;break;}
 if(!dom)keep.push_back(i);}
 cout<<"Inclusion-minimal residual products "<<keep.size()<<endl;
 FILE*out=fopen(argv[2],"wb");
 for(int i:keep){int ids[]={rr[i].second.first,rr[i].second.second};fwrite(ids,4,2,out);}
 fclose(out);
}
'''
with tempfile.TemporaryDirectory() as td:
    W=Path(td);cc(test,W/"check")
    with (W/"data").open("wb") as o:
        o.write(ix.tobytes()+root.tobytes()+struct.pack("<ii",len(nodes),len(M)))
        for l,r,n,j,m in nodes:o.write(struct.pack("<4i",l,r,n,j)+m.to_bytes(112,"little"))
    print("Beginning exact two-letter reduction",round(time.monotonic()-T,1),flush=True)
    try:
        p=subprocess.run([str(W/"check"),str(W/"data"),str(W/"res")],capture_output=True,timeout=185,check=True)
        print(p.stdout.decode(),flush=True)
        rr=np.fromfile(W/"res",dtype="<i4").reshape(-1,2)
    except subprocess.TimeoutExpired as e:
        print("Reduction time cap",(e.stdout or b"").decode(),flush=True)
        rr=np.zeros((0,2),dtype=int)

# A four-negative four-letter word must have two consecutive residual pairs
# even after choosing genuine contained minima. Test all distinct pairs of
# residual minima by their mutually transposed orbit masks.
from functools import lru_cache
@lru_cache(maxsize=256)
def mat(a):
    return np.unpackbits(np.frombuffer(a.to_bytes(109,"little"),np.uint8),bitorder="little")[ix].astype(bool)
rmap={S[j]:i for i,j in enumerate(root)}
orbrow=[rmap[t[:4]] for t in pats]
orbcol=[S.index(t[4:]) for t in pats]
tr=[pid[norm(t[4:]+t[:4])] for t in pats]
P2=[]
for i,j in rr:
    y=mat(M[int(i)])[root]@mat(M[int(j)])
    z=y[orbrow,orbcol]
    P2.append((int.from_bytes(np.packbits(z,bitorder="little").tobytes(),"little"),
               int.from_bytes(np.packbits(z[tr],bitorder="little").tobytes(),"little")))
if len(P2)<=15000:
    neg=[(i,j) for i,(a,_) in enumerate(P2) for j,(_,b) in enumerate(P2) if not a&b]
    print("Four-negative ordered residual-minimum pairs",len(neg),"of",len(P2)**2,flush=True)
    if neg:
        i,j=neg[0]
        word=[rep[M[int(h)]] for h in (*rr[i],*rr[j])]
        print("First genuine four-negative length-four word",[(F[k],o) for k,o in word],flush=True)
print("Elapsed",round(time.monotonic()-T,1),flush=True)
```
