```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
import tempfile, subprocess, struct, time
import numpy as np
import networkx as nx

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
            yield rel(g,o);return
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
    for o in permutations(range(4)):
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
        nodes.append((-1,-1,1,V[0],M[V[0]]));return len(nodes)-1
    p=M[V[0]]
    p=M[max(V,key=lambda i:(M[i]^p).bit_count())]
    q=M[max(V,key=lambda i:(M[i]^p).bit_count())]
    delta=p^q
    V.sort(key=lambda i:((M[i]^p)&delta).bit_count())
    mid=len(V)//2
    l=tree(V[:mid]);r=tree(V[mid:])
    nodes.append((l,r,len(V),-1,nodes[l][4]&nodes[r][4]))
    return len(nodes)-1
tree(list(range(len(M))))
red=r'''
#include <bits/stdc++.h>
using namespace std;using U=uint64_t;
struct Rows{U w[21]{};
 bool sub(const Rows&y)const{for(int j=0;j<21;j++)if(w[j]&~y.w[j])return false;return true;}
 bool operator==(const Rows&y)const{return !memcmp(w,y.w,sizeof(w));}};
struct Hash{size_t operator()(const Rows&r)const{U h=12345;for(U x:r.w)h=(h^(x+(h>>23)))*0xbf58476d1ce4e5b9ull;return h;}};
struct Node{int l,r,n,id;U sig[14],mat[144][3]{};Rows rows;};
vector<Node> v;vector<Rows> mins;unordered_map<Rows,bool,Hash> memo;
uint16_t ix[144][144],root[7];long long yes=0,no=0;
Rows mul(const Rows&a,const U b[144][3]){
 Rows y;for(int s=0;s<7;s++)for(int k=0;k<3;k++)for(U u=a.w[s*3+k];u;u&=u-1){
 const U*z=b[64*k+__builtin_ctzll(u)];for(int j=0;j<3;j++)y.w[3*s+j]|=z[j];}return y;}
bool has(const Rows&y){
 auto it=memo.find(y);if(it!=memo.end())return it->second;
 bool ok=false;for(auto&r:mins)if(r.sub(y)){ok=true;break;}
 if(memo.size()<800000)memo.emplace(y,ok);return ok;}
void solve(int a,int b){
 auto &x=v[a],&y=v[b];Rows z=mul(x.rows,y.mat);
 if(has(z)){yes+=1LL*x.n*y.n;return;}
 if(x.n==1&&y.n==1){no++;printf("%d %d\n",x.id,y.id);return;}
 if(x.n>=y.n){solve(x.l,b);solve(x.r,b);}else{solve(a,y.l);solve(a,y.r);}}
int main(int argc,char**argv){FILE*f=fopen(argv[1],"rb");int nn,ns;
 if(!f||fread(ix,sizeof(ix),1,f)!=1||fread(root,sizeof(root),1,f)!=1||
 fread(&nn,4,1,f)!=1||fread(&ns,4,1,f)!=1)return 2;
 v.resize(nn);mins.resize(ns);
 for(auto &x:v){
 if(fread(&x.l,4,4,f)!=4||fread(x.sig,8,14,f)!=14)return 3;
 for(int i=0;i<144;i++)for(int j=0;j<144;j++){
 int k=ix[i][j];if((x.sig[k/64]>>(k%64))&1)x.mat[i][j/64]|=U(1)<<(j%64);}
 for(int i=0;i<7;i++)memcpy(x.rows.w+3*i,x.mat[root[i]],24);
 if(x.n==1)mins[x.id]=x.rows;}
 solve(nn-1,nn-1);return yes+no!=1LL*ns*ns;}
'''
with tempfile.TemporaryDirectory() as td:
    W=Path(td);cc(red,W/"red")
    with (W/"data").open("wb") as o:
        o.write(ix.tobytes()+root.tobytes()+struct.pack("<ii",len(nodes),len(M)))
        for l,r,n,j,m in nodes:o.write(struct.pack("<4i",l,r,n,j)+m.to_bytes(112,"little"))
    run=subprocess.run([str(W/"red"),str(W/"data")],capture_output=True,check=True,timeout=140)
D=[tuple(map(int,line.split())) for line in run.stdout.splitlines()]
assert len(D)==len(set(D))==240

# For a shortest four-negative word of length >=5, EVERY adjacent pair
# must be irreducible, not just a pair in one chosen factorisation. Otherwise
# shorten by one, contradicting minimality since all lengths 3 and 4 close.
@lru_cache(maxsize=1024)
def mat(a):
    return np.unpackbits(np.frombuffer(a.to_bytes(109,"little"),np.uint8),bitorder="little")[ix].astype(bool)
rmap={S[j]:i for i,j in enumerate(root)}
ri=np.array([rmap[t[:4]] for t in pats]);ci=np.array([S.index(t[4:]) for t in pats])
@lru_cache(maxsize=100000)
def mul(a,b):
    f=mat(a)[root]@mat(b)
    return int.from_bytes(np.packbits(f[ri,ci],bitorder="little").tobytes(),"little")
diag=sum(1<<j for j,t in enumerate(pats) if t[:4]==t[4:])
identity=diag
assert all(mul(identity,M[j])==M[j]==mul(M[j],identity) for j in (0,123,6383))
res={mul(M[i],M[j]):(i,j) for i,j in D}
assert len(res)==73
assert all(not any(x&r==x for x in M) for r in res)
def cyclic_core(graph):
    good=nx.DiGraph()
    for s in nx.strongly_connected_components(graph):
        if len(s)>1 or any(graph.has_edge(x,x) for x in s):
            good.update(graph.subgraph(s))
    return good
g=nx.DiGraph()
g.add_edges_from(((i,),(j,)) for i,j in D)
print("Irreducible-pair graph",len(g),g.number_of_edges(),
      "SCC sizes",Counter(map(len,nx.strongly_connected_components(g))),flush=True)
g=cyclic_core(g)
# All surviving cyclic words have every window in this overlap graph.
# A window may be replaced by any strictly shorter real word whose whole
# labelled transfer relation is contained in the window relation.
@lru_cache(maxsize=100000)
def wordprod(w):
    if len(w)==1:return M[w[0]]
    return mul(wordprod(w[:-1]),M[w[-1]])
def explain(w):
    return [(F[k],o) for k,o in (rep[M[j]] for j in w)]
def orb(w):
    return min(w[i:]+w[:i] for i in range(len(w)))
def check_short(h,g):
    # Before shortening windows of length h to one letter, separately check
    # critical rings of length <=h+1 (the reduced length might drop below 3).
    q=Counter();seen=set()
    for start in g:
        def dfs(u,w,remaining):
            if not remaining:
                if u==start:
                    word=orb(w)
                    if word not in seen:
                        seen.add(word);q[len(w)]+=1
                        if not wordprod(word)&diag:
                            print("FOUR-NEGATIVE CRITICAL RING",explain(word),flush=True)
                            return False
                return True
            return all(dfs(v,w+(u[0],),remaining-1) for v in g[u])
        for n in range(max(5,h),h+2):
            if not dfs(start,(),n):return False
    if q:print("Direct closing tests for short critical cycles",dict(q),flush=True)
    return True
for h in range(3,9):
    print("Cyclic critical windows before length",h,"vertices",len(g),"arcs",g.number_of_edges(),flush=True)
    if not g:
        print("ALL LENGTHS CERTIFIED: no cyclic word can be shortest four-negative at length >=5.",flush=True)
        break
    if not check_short(h,g):break
    triples=nx.DiGraph();counts=Counter()
    for a,b in g.edges():
        for c in g[b]:
            w=a+(b[-1],c[-1])
            assert len(w)==h
            p=wordprod(w)
            if any((x&p)==x for x in M):
                counts["contains one letter"]+=1
            elif any((x&p)==x for x in res):
                counts["contains two-letter residual"]+=1
            else:
                triples.add_edge(w[:-1],w[1:])
                counts["unresolved"]+=1
    print("Window reduction",h,dict(counts),flush=True)
    g=cyclic_core(triples)
    if time.monotonic()-T>235:
        print("Stopped with unresolved critical components",flush=True);break
else:
    print("Final critical vertices/arcs",len(g),g.number_of_edges(),flush=True)
if g:
    print("First remaining SCCs",[(len(s),list(s)[:3]) for s in
          sorted(nx.strongly_connected_components(g),key=len,reverse=True)[:6]],flush=True)
print("Elapsed",round(time.monotonic()-T,1),flush=True)
```
