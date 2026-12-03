```python
from itertools import product, permutations, combinations
from collections import defaultdict, Counter, deque
from functools import lru_cache
from pathlib import Path
import tempfile, subprocess, time
import numpy as np

start = time.monotonic()

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def relabel(g, order):
    pos = {v:1<<i for i,v in enumerate(order)}
    return tuple(sum(pos[w] for w in bits(g[v])) for v in order)

def bfs_encodings(g):
    def visit(o,m,i):
        if len(o)==len(g):
            yield relabel(g,o)
            return
        a=g[o[i]] & ~m
        for z in permutations(bits(a)):
            yield from visit(o+z,m|a,i+1)
    for r in range(len(g)):
        yield from visit((r,),1<<r,0)

def parents(n):
    g=[0]*n
    seen=set()
    def visit(i,k):
        if i==k:
            if k==n and tuple(g) not in seen:
                t=tuple(g)
                seen.update(bfs_encodings(t))
                yield t
            return
        d=3-g[i].bit_count()
        avail=[v for v in range(i+1,k) if g[v].bit_count()<3]
        for j in range(max(0,k+d-n),min(d,len(avail))+1):
            end=k+d-j
            for old in combinations(avail,j):
                ns=old+tuple(range(k,end))
                m=sum(1<<v for v in ns)
                g[i]^=m
                for v in ns:g[v]^=1<<i
                yield from visit(i+1,end)
                for v in ns:g[v]^=1<<i
                g[i]^=m
    return list(visit(0,1))

def canon(g):
    p=sum(1<<v for v,r in enumerate(g) if r.bit_count()==2)
    def visit(cc):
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
        if len(cc)==len(g):return relabel(g,[d.bit_length()-1 for d in cc])
        _,j=min((d.bit_count(),j) for j,d in enumerate(cc) if d&(d-1))
        d=cc[j]
        return min(visit(cc[:j]+[1<<v,d^(1<<v)]+cc[j+1:]) for v in bits(d))
    return visit([d for d in (p,((1<<len(g))-1)^p) if d])

F=[]
for n in (4,6,8,10,12,14):
    if n<14:
        P=parents(n)
    else:
        g=[0]*14
        for i in range(7):
            for d in (0,1,3):
                j=7+(i+d)%7
                g[i]|=1<<j
                g[j]|=1<<i
        P=[tuple(g)]
    fs=set()
    for g in P:
        ed=[(i,j) for i in range(n) for j in bits(g[i]) if j>i]
        for (a,b),(c,d) in combinations(ed,2):
            if len({a,b,c,d})!=4:continue
            f=list(g)
            for u,v in ((a,b),(c,d)):
                f[u]^=1<<v
                f[v]^=1<<u
            m=fr=1
            while fr:
                nb=0
                for v in bits(fr):nb|=f[v]
                fr=nb & ~m
                m|=fr
            if m.bit_count()==n:fs.add(canon(f))
    F.extend(sorted(fs))
assert len(F)==2122

def norm(t):
    d={}
    return tuple(d.setdefault(v,len(d)) for v in t)
def pack(a):return np.packbits(a,axis=-1,bitorder="little")
def integer(a):return int.from_bytes(a.tobytes(),"little")
def unpack(V,m):
    b=b"".join(v.to_bytes((m+7)//8,"little") for v in V)
    return np.unpackbits(np.frombuffer(b,dtype=np.uint8).reshape(len(V),-1),
                         axis=1,count=m,bitorder="little")
orders=list(permutations(range(4)))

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

states={};pats={};ix={};C={};R={};root={};eye={}
types=sorted({norm(t) for t in product(range(4),repeat=4) if t[0]!=t[1] and t[2]!=t[3]})
with tempfile.TemporaryDirectory() as td:
    W=Path(td)
    exe=W/"enum"
    subprocess.run(["c++","-x","c++","-std=c++17","-O3","-o",str(exe),"-"],
                   input=enum.encode(),check=True)
    data="".join(" ".join(map(str,(len(g),*g)))+"\n" for g in F).encode()
    for q in (4,5):
        S=states[q]=[s for s in product(range(q),repeat=4) if s[0]!=s[1] and s[2]!=s[3]]
        pats[q]=sorted({norm(s+t) for s in S for t in S})
        pid={t:i for i,t in enumerate(pats[q])}
        ix[q]=np.array([[pid[norm(s+t)] for t in S] for s in S],dtype=np.int16)
        root[q]=[S.index(t) for t in types]
        eye[q]=pack(np.eye(len(S),dtype=np.uint8)[root[q]])
        cm=[0]*49
        for j,t in enumerate(pats[q]):
            cm[7*types.index(norm(t[:4]))+types.index(norm(t[4:]))]|=1<<j
        v=(1,3,4,6,0,2,5,7)
        raw=sorted({norm(tuple(t[i] for i in v)) for t in pats[q]})
        ids={t:i for i,t in enumerate(raw)}
        lut=np.full(q**8,-1,dtype=np.int32)
        for k,r in enumerate(product(range(q),repeat=8)):
            t=r[::-1]
            if all(t[i]!=t[i+4] for i in range(4)):lut[k]=ids[norm(t)]
        lut.tofile(W/"lut")
        run=subprocess.run([str(exe),str(q),str(len(raw)),str(W/"lut")],
                           input=data,capture_output=True,check=True)
        a=np.unpackbits(np.frombuffer(run.stdout,dtype=np.uint8).reshape(len(F),-1),
                        axis=1,count=len(raw),bitorder="little")
        ar=[]
        for o in orders:
            k=tuple(v[a+o.index(i)] for a in (0,4) for i in range(4))
            idx=[ids[norm(tuple(t[j] for j in k))] for t in pats[q]]
            ar.extend(map(integer,pack(a[:,idx])))
        R[q]=ar
        C[q]={x:sum(1<<j for j,m in enumerate(cm) if x&m) for x in set(ar)}

rep={pair:i for i,pair in enumerate(zip(R[4],R[5])) if pair[1]}
assert len(rep)==32758
diag=sum(1<<(8*i) for i in range(7))
low=(1<<49)-1
def minimal(it):
    out=[]
    for a in sorted(set(it),key=lambda x:(x.bit_count(),x)):
        if not any(x&a==x for x in out):out.append(a)
    return tuple(out)
def transpose(a):
    return sum(1<<(7*(k%7)+k//7) for k in bits(a))
@lru_cache(maxsize=16384)
def pmul(a,b):
    rows=[(b>>(7*i))&127 for i in range(7)]
    r=0
    for k in bits(a):r|=rows[k%7]<<(7*(k//7))
    return r
gset={(C[4][a],C[5][b]) for a,b in rep}
single=[minimal(a for a,b in gset if b>>k&1) for k in range(49)]
step=[[(k%7,a) for k in range(7*s,7*s+7) for a in single[k]] for s in range(7)]
ctx={}
for s in range(7):
    ac=[set(single[7*s+t]) for t in range(7)]
    queue=deque((t,m) for t,row in enumerate(ac) for m in row)
    while queue:
        t,m=queue.popleft()
        if m not in ac[t]:continue
        for u,a in step[t]:
            v=pmul(m,a)
            row=ac[u]
            if v in row or any(x&v==x for x in row):continue
            row.difference_update([x for x in row if x&v==v])
            row.add(v)
            queue.append((u,v))
    for t in range(7):ctx[t,s]=tuple(transpose(x) for x in ac[t])
assert sum(map(len,ctx.values()))==672
assert all(m&diag for s in range(7) for m in ctx[s,s])

A=sorted({a for a,b in rep})
au=unpack(A,len(pats[4]))
flags=[0]*len(A)
tc=[[i for i,t in enumerate(states[4]) if norm(t)==u] for u in types]
for i in range(7):
    for j,tt in enumerate(tc):
        count=au[:,ix[4][root[4][i],tt]].sum(axis=1)
        k=7*i+j
        for z,d in enumerate(map(int,count)):
            if d:flags[z]|=1<<k
            if 2*d>len(tt):flags[z]|=1<<(k+49)
            if d==len(tt):flags[z]|=1<<(k+98)
flag=dict(zip(A,flags))
grp={}
for a,b in rep:grp[flag[a]]=grp.get(flag[a],0)|C[5][b]
mins=[]
for z,u in sorted(grp.items(),key=lambda p:(p[0].bit_count(),p[0])):
    for x,v in mins:
        if x&z==x:
            u&=~v
            if not u:break
    if u:mins.append((z,u))
assert len(mins)==155

# Sound block-density calculus. The S4 action is transitive on each
# endpoint type, so a nonempty block is biregular. In a product its
# density is at least the maximum of the two densities along any
# nonempty route. Two densities >1/2 guarantee every pair of endpoints.
# At positive remaining length a prefix is harmless if one full block
# intersects every possible reversed complementary four-type relation.
search=r'''
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
struct M{U n,h,f;
 bool operator<(const M& y)const{return tie(n,h,f)<tie(y.n,y.h,y.f);}
 bool operator==(const M&y)const{return n==y.n&&h==y.h&&f==y.f;}
 bool sub(const M&y)const{return !(n&~y.n)&&!(h&~y.h)&&!(f&~y.f);}
 int wt()const{return __builtin_popcountll(n)+__builtin_popcountll(h)+__builtin_popcountll(f);}
};
struct Letter{unsigned char im[3][128];U eligible;M m;};
U prod(U a,const unsigned char*b){
 U out=0;for(int i=0;i<7;i++,a>>=7)out|=U(b[a&127])<<(7*i);
 return out;
}
M mul(const M&x,const Letter&y){
 return {prod(x.n,y.im[0]),
         prod(x.h,y.im[0])|prod(x.n,y.im[1]),
         prod(x.f,y.im[0])|prod(x.n,y.im[2])|prod(x.h,y.im[1])};
}
int main(){
 int N;cin>>N;vector<Letter>g(N);vector<pair<int,int>> steps[7];
 for(int k=0;k<N;k++){
  auto &z=g[k];cin>>z.m.n>>z.m.h>>z.m.f>>z.eligible;
  U ar[]={z.m.n,z.m.h,z.m.f};
  for(int j=0;j<3;j++){z.im[j][0]=0;
   for(int m=1;m<128;m++)z.im[j][m]=z.im[j][m&(m-1)]|
    ((ar[j]>>(7*__builtin_ctz(m)))&127);}
  for(int i=0;i<49;i++)if((z.eligible>>i)&1)steps[i/7].push_back({i%7,k});
 }
 vector<U> ctx[7][7];for(auto& row:ctx)for(auto& c:row){
  int n;cin>>n;while(n--){U v;cin>>v;c.push_back(v);}
 }
 U diag=0;for(int i=0;i<7;i++)diag|=U(1)<<(8*i);
 for(int s=0;s<7;s++){
  using Layer=array<vector<M>,7>;
  Layer cur;cur[s].push_back({diag,0,0}); // Identity is not a full type block.
  for(int h=1;h<=12;h++){
   array<set<M>,7> cand;long long edges=0,weak=0,safe=0;
   for(int t=0;t<7;t++)for(auto &x:cur[t])for(auto [u,k]:steps[t]){
    M y=h==1?g[k].m:mul(x,g[k]);edges++;
    if(u==s && !(diag&y.f))weak++;
    bool may=false;for(U v:ctx[s][u])if(!(v&y.f)){may=true;break;}
    if(may)cand[u].insert(y);else safe++;
   }
   Layer nxt;int size=0;
   for(int u=0;u<7;u++){
    vector<M> v(cand[u].begin(),cand[u].end());
    sort(v.begin(),v.end(),[](const M&a,const M&b){
     return a.wt()!=b.wt()?a.wt()<b.wt():a<b;});
    for(auto &m:v){
     bool dom=false;for(auto &x:nxt[u])if(x.sub(m)){dom=true;break;}
     if(!dom)nxt[u].push_back(m);
    }
    sort(nxt[u].begin(),nxt[u].end());size+=nxt[u].size();
   }
   cout<<"density start="<<s<<" length="<<h<<" extensions="<<edges
       <<" weak-closes="<<weak<<" harmless-prefixes="<<safe<<" retained="<<size;
   if(cur==nxt)cout<<" FIXED";
   cout<<endl;
   if(!size||cur==nxt)break;
   cur=move(nxt);
  }
 }
}
'''
with tempfile.TemporaryDirectory() as td:
    exe=Path(td)/"density"
    subprocess.run(["c++","-x","c++","-std=c++17","-O3","-o",str(exe),"-"],
                   input=search.encode(),check=True)
    inp=[str(len(mins))]
    inp+=[" ".join(map(str,(z&low,(z>>49)&low,z>>98,u))) for z,u in mins]
    inp+=[" ".join(map(str,(len(ctx[s,t]),*ctx[s,t]))) for s in range(7) for t in range(7)]
    try:
        p=subprocess.run([str(exe)],input=("\n".join(inp)+"\n").encode(),
                         capture_output=True,check=True,timeout=100)
        print(p.stdout.decode(),flush=True)
    except subprocess.TimeoutExpired as e:
        print("Density closure time cap.",(e.stdout or b"").decode()[-3000:],flush=True)

# Fully labelled paired semigroup for the small alphabet. Use an exact
# five frontier here, not just its type projection. Pruning a union of
# whole four-type blocks is valid by the independently checked cyclic
# type inclusion above; it rules out every continuation around the ring.
@lru_cache(maxsize=1024)
def mat(q,a):
    return pack(unpack([a],len(pats[q]))[0][ix[q]])
def advance(f,a,q):
    b=mat(q,a)
    selected=np.unpackbits(f,axis=1,count=len(b),bitorder="little").astype(bool)
    return np.array([np.bitwise_or.reduce(b[s],axis=0,initial=0) for s in selected])
@lru_cache(maxsize=65536)
def block_info(buf):
    f=np.unpackbits(np.frombuffer(buf,np.uint8).reshape(7,-1),axis=1,bitorder="little")
    n=full=0
    for j,tt in enumerate(tc):
        for i,d in enumerate(map(int,f[:,tt].sum(axis=1))):
            if d:n|=1<<(7*i+j)
            if d==len(tt):full|=1<<(7*i+j)
    return n,full
@lru_cache(maxsize=131072)
def right4(buf,a):
    f=np.frombuffer(buf,np.uint8).reshape(7,-1)
    return advance(f,a,4).tobytes()
def hasloop(buf,q):
    return bool(np.any(np.frombuffer(buf,np.uint8).reshape(7,-1)&eye[q]))
def describe(i):
    o,j=divmod(i,len(F))
    return F[j],orders[o]

for limit in (6,8):
    small=sorted({(a,b) for i,(a,b) in enumerate(zip(R[4],R[5]))
                  if b and len(F[i%len(F)])<=limit})
    Q=deque([(eye[4].tobytes(),eye[5].tobytes(),())])
    seen=set();sc=Counter();hit=None
    stop=time.monotonic()+min(65,max(0,260-(time.monotonic()-start)))
    while Q and time.monotonic()<stop and len(seen)<100000 and hit is None:
        f,g,w=Q.popleft()
        sc["expanded"]+=1
        for i,(a,b) in enumerate(small):
            h=right4(f,a)
            n,full=block_info(h)
            if n==full:
                sc["saturated"]+=1
                continue
            j=advance(np.frombuffer(g,np.uint8).reshape(7,-1),b,5).tobytes()
            key=(h,j)
            if key in seen:continue
            seen.add(key)
            nw=w+(i,)
            if not hasloop(h,4):
                sc["nonloop four products"]+=1
                if hasloop(j,5):
                    hit=[describe(rep[small[k]]) for k in nw]
                    break
            sc["max depth"]=max(sc["max depth"],len(nw))
            Q.append((h,j,nw))
    print("Full paired closure up to parent order",limit,"letters",len(small),
          "distinct nonsaturated pairs",len(seen),"pending",len(Q),
          "counts",dict(sc),"exact transfer hit",hit,
          "elapsed",round(time.monotonic()-start,1),flush=True)
    if hit:break
```
