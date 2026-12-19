```python
from itertools import product, permutations, combinations
from pathlib import Path
import tempfile, subprocess, time
import numpy as np
import networkx as nx
from pysat.solvers import Solver

P=nx.petersen_graph()
N=[sorted(P[i]) for i in P]
per=list(permutations(range(3)))
aut=list(nx.algorithms.isomorphism.GraphMatcher(P,P).isomorphisms_iter())
seen=set(); sites=[]
for S in combinations(range(10),3):
    if S not in seen:
        sites.append(S)
        seen.update(tuple(sorted(h[v] for v in S)) for h in aut)

def rectangles(S):
    bare=sorted(set(P)-set(S))
    def port(x,y):return (x,N[x].index(y)) if x in S else x
    g=nx.Graph()
    for x,y in P.edges:g.add_edge(port(x,y),port(y,x))
    ports=[(x,j) for x in S for j in range(3)]
    for x in S:g.add_edges_from(combinations([(x,j) for j in range(3)],2))
    ds=dict(nx.all_pairs_shortest_path_length(g))
    links=[]
    for a,b in combinations(S,2):
        if P.has_edge(a,b):
            links.append((ports.index(port(a,b)),ports.index(port(b,a)),1))
        else:
            for t in (set(N[a])&set(N[b]))-set(S):
                links.append((ports.index(port(a,t)),ports.index(port(b,t)),2))
    # A conflict across length three is impossible between different expanded
    # pieces once every expanded port is D-free. A length-two C conflict
    # through a bare vertex requires C on both incident ports.
    reqs=set()
    for col in product(range(4),repeat=len(bare)):
        if any(col[i]==col[j] and ds[x][y]<=(1,1,2,3)[col[i]]
               for i,x in enumerate(bare) for j,y in enumerate(bare[:i])):continue
        r=[]
        for p in ports:
            m,c,d=3,0,1
            for x,k in zip(bare,col):
                ell=ds[p][x]
                if k<2 and ell==1:m&=~(1<<k)
                if k==2:c=max(c,3-ell)
                if k==3:d=max(d,4-ell)
            r.append(12*m+4*c+d)
        reqs.add(tuple(r))
    def meet(t,m,c,d):return 12*((t//12)&m)+4*max(t//4%3,c)+max(t%4,d)
    for i,j,ell in links:
        new=set()
        spl=[(s,c,d,3^s,2-c,3-d) for s,c,d in product(range(4),range(3),(1,2))] if ell==1 else [(3,1,1,3,0,1),(3,0,1,3,1,1)]
        for r in reqs:
            for a,b,c,d,e,f in spl:
                u=meet(r[i],a,b,c);v=meet(r[j],d,e,f)
                # With D forbidden a port excluding both lows and C is impossible.
                if (u//12==0 and u//4%3) or (v//12==0 and v//4%3):continue
                q=list(r);q[i]=u;q[j]=v;new.add(tuple(q))
        reqs=new
    return sorted(reqs)

raw=[rectangles(S) for S in sites]
keys=sorted({tuple(row[h+i] for i in p) for rr in raw for row in rr for h in (0,3,6) for p in per})
ix={q:i for i,q in enumerate(keys)}
boxes=[np.array([[ix[r[i:i+3]] for i in (0,3,6)] for r in rr],dtype=np.int32) for rr in raw]
del raw
pm=np.array([[ix[tuple(q[p.index(j)] for j in range(3))] for q in keys] for p in per])
print("triple orbits, rectangle counts",list(zip(sites,map(len,boxes))),"contract columns",len(keys),flush=True)

src=r'''
#include <bits/stdc++.h>
using namespace std;
using U=unsigned;
int lo(U x){return __builtin_ctz(x);}
int pc(U x){return __builtin_popcount(x);}
struct G{
 int n=0;array<U,20>a{};
 void e(int x,int y){assert(x!=y&&!(a[x]>>y&1));a[x]|=1u<<y;a[y]|=1u<<x;}
 void d(int x,int y){a[x]^=1u<<y;a[y]^=1u<<x;}
 int root()const{for(int i=0;i<n;i++)if(pc(a[i])==2)return i;abort();}
 vector<pair<int,int>> es()const{vector<pair<int,int>>r;for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(a[i]>>j&1)r.push_back({i,j});return r;}
};
string canon(const G&g,vector<U> c){
 for(;;){bool split=false;
 for(U s:c){vector<U>d;for(U t:c){if(!(t&(t-1))){d.push_back(t);continue;}
 U b[4]={};for(U k=t;k;k&=k-1)b[pc(g.a[lo(k)]&s)]|=k&-k;
 for(U x:b)if(x)d.push_back(x);}
 if(d.size()>c.size()){c.swap(d);split=true;break;}}
 if(!split)break;}
 int z=-1,best=99;for(int i=0;i<(int)c.size();i++)if(pc(c[i])>1&&pc(c[i])<best)z=i,best=pc(c[i]);
 if(z<0){string s;for(int i=0;i<g.n;i++){U r=0;for(int j=0;j<i;j++)if(g.a[lo(c[i])]&c[j])r|=1u<<j;s+=char(r);s+=char(r>>8);}return s;}
 U t=c[z],seen=0;string res;
 for(U k=t;k;k&=k-1){U b=k&-k;bool twin=false;for(U h=seen;h;h&=h-1)
 if(!((g.a[lo(b)]^g.a[lo(h)])&~(b|(h&-h)))){twin=true;break;}
 if(twin)continue;seen|=b;auto d=c;d[z]=b;d.insert(d.begin()+z+1,t^b);
 string s=canon(g,d);if(res.empty()||s<res)res=move(s);}return res;
}
vector<G> cub[17],pole[17];
void dia(G&g,int a){for(auto [x,y]:vector<pair<int,int>>{{0,1},{0,2},{1,2},{1,3},{2,3}})g.e(a+x,a+y);}
void census(){
 int expect[]={0,0,1,2,5,19,85,509,4060};
 for(int n=4;n<=16;n++){unordered_set<string> keys;
 auto put=[&](G g){U full=(1u<<n)-1;vector<U> c={full};
 if(n%2){U b=1u<<g.root();c={b,full^b};}
 if(keys.insert(canon(g,c)).second)(n%2?pole[n]:cub[n]).push_back(g);};
 if(n%2){
 if(n>11)continue;
 for(auto&h:cub[n-1])for(auto [x,y]:h.es()){G g=h;int r=g.n++;g.d(x,y);g.e(x,r);g.e(r,y);put(g);}
 for(auto g:pole[n-2]){int t=g.root(),a=g.n++,b=g.n++,x=lo(g.a[t]),y=lo(g.a[t]^(1u<<x));
 g.d(t,x);g.d(t,y);g.e(t,a);g.e(t,b);g.e(a,b);g.e(a,x);g.e(b,y);put(g);}
 for(auto g:pole[n-4]){int t=g.root(),a=g.n;g.n+=4;dia(g,a);g.e(t,a);put(g);}continue;}
 if(n==4){G g;g.n=4;for(int i=0;i<4;i++)for(int j=0;j<i;j++)g.e(i,j);put(g);}
 for(auto&h:cub[n-2]){auto es=h.es();for(int i=0;i<(int)es.size();i++)for(int j=0;j<i;j++){
 auto[a,b]=es[i];auto[c,d]=es[j];G g=h;int x=g.n++,y=g.n++;g.d(a,b);g.d(c,d);
 g.e(a,x);g.e(b,x);g.e(c,y);g.e(d,y);g.e(x,y);put(g);}}
 for(int k=5;k<=n/2;k+=2)for(auto&h:pole[k])for(auto&j:pole[n-k]){
 G g=h;g.n=n;for(auto [a,b]:j.es())g.e(k+a,k+b);g.e(h.root(),k+j.root());put(g);}
 if(n>=8&&n%4==0){G g;g.n=n;for(int i=0;i<n;i+=4){dia(g,i);g.e(i+3,(i+4)%n);}put(g);}
 if(n==14){G g;g.n=n;for(int i=2;i<n;i+=4){dia(g,i);g.e(0,i);g.e(1,i+3);}put(g);}
 assert(int(cub[n].size())==expect[n/2]);}}
using K=bitset<48*48*48>;
int code(int x,int y,int z){return 48*48*x+48*y+z;}
K mask[3][4];int stride[3]={2304,48,1};
void init(){for(int i=0;i<48*48*48;i++)for(int j=0;j<3;j++){
 int t=i/stride[j]%48;mask[j][0][i]=t/4%3>0;mask[j][1][i]=t%4>0;
 mask[j][2][i]=!(t/12&1);mask[j][3][i]=!(t/12&2);}}
struct Piece{
 G g;int p[3];U full;U ball[4][20]{},nb[3][256]{};
 Piece(const G&base,int del){int mp[20],k=0,j=0;g.n=base.n-1;
 for(int i=0;i<base.n;i++)if(i!=del){mp[i]=k++;if(base.a[del]>>i&1)p[j++]=mp[i];}
 assert(j==3);for(auto [a,b]:base.es())if(a!=del&&b!=del)g.e(mp[a],mp[b]);
 full=(1u<<g.n)-1;
 for(int h=0;h<3;h++)for(int m=1;m<256;m++){int v=h*8+lo(m);nb[h][m]=nb[h][m&(m-1)]|(v<g.n?g.a[v]:0);}
 for(int i=0;i<g.n;i++){ball[0][i]=1u<<i;for(int r=1;r<=3;r++)ball[r][i]=ball[r-1][i]|adj(ball[r-1][i]);}}
 U adj(U m)const{return nb[0][m&255]|nb[1][m>>8&255]|nb[2][m>>16];}
 bool connected(){U m=1;for(;;){U q=m|adj(m);if(q==m)return m==full;m=q;}}
 struct Pack{U m;array<int,3>d;};
 void packs(int r,U m,U can,vector<Pack>&out){
 array<int,3>d;for(int j=0;j<3;j++){int a=0;while(a<r&&!(ball[a][p[j]]&m))a++;d[j]=a;}
 out.push_back({m,d});
 while(can){U u=can&-can;can^=u;packs(r,m|u,can&~ball[r][lo(u)],out);}}
 K rights(){
 K s;U ps=(1u<<p[0])|(1u<<p[1])|(1u<<p[2]);
 vector<Pack>cs,ds;packs(2,0,full,cs);packs(3,0,full&~ps,ds);
 for(auto&c:cs)for(auto&d:ds){if(c.m&d.m)continue;
 U low=full&~(c.m|d.m),left=low,a=0,flips[3]={};int nf=0;bool ok=true;
 while(left){U f=left&-left,u=f,v=0;bool even=true;
 while(f){U ns=adj(f)&low;if(ns&(even?u:v)){ok=false;break;}f=ns&~(u|v);even=!even;if(even)u|=f;else v|=f;}
 if(!ok)break;U comp=u|v;if(comp&ps)flips[nf++]=comp;a|=u;left&=~comp;}
 if(!ok)continue;
 for(int mask=0;mask<(1<<nf);mask++){U x=a;for(int j=0;j<nf;j++)if(mask>>j&1)x^=flips[j];
 int t[3];for(int j=0;j<3;j++){int m=c.d[j]==0?0:(x>>p[j]&1?1:2);t[j]=12*m+4*c.d[j]+d.d[j];}
 s.set(code(t[0],t[1],t[2]));}}
 for(int j=0;j<3;j++){int w=stride[j];
 for(int i=0;i<2;i++)s|=(s&mask[j][0])>>(4*w);
 for(int i=0;i<3;i++)s|=(s&mask[j][1])>>w;
 s|=(s&mask[j][2])<<(12*w);s|=(s&mask[j][3])<<(24*w);}
 return s;
 }};
int main(){
 init();int m;cin>>m;vector<int> keys(m);for(int&x:keys){int a,b,c;cin>>a>>b>>c;x=code(a,b,c);}
 census();vector<G> gs;for(int n=4;n<=16;n+=2)for(auto&g:cub[n])gs.push_back(g);
 for(int t=0;t<2;t++){G g;cin>>g.n;for(int j=0;j<g.n;j++)cin>>g.a[j];gs.push_back(g);}
 ofstream out("mat",ios::binary),des("describe");int n=0;
 for(auto&g:gs)for(int v=0;v<g.n;v++){Piece h(g,v);if(!h.connected())continue;
 K b=h.rights();vector<unsigned char> row((m+7)/8);for(int i=0;i<m;i++)if(b[keys[i]])row[i/8]|=1<<(i%8);
 out.write((char*)row.data(),row.size());des<<v;for(int i=0;i<g.n;i++)des<<" "<<g.a[i];des<<"\n";n++;}
 cout<<"connected deletions "<<n<<endl;assert(n==72924);
}
'''
data=str(len(keys))+"\n"+"\n".join(" ".join(map(str,q)) for q in keys)+"""
14 28 76 515 1027 4129 2128 8226 3584 14336 1156 648 416 8464 4416
18 50 131077 74 16404 65545 8257 32804 26624 45056 99328 133632 132224 82176 416 4232 832 4624 3074
"""
with tempfile.TemporaryDirectory(dir=".") as d:
    p=Path(d);(p/"go.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","go.cpp","-o","go"],cwd=p,check=True)
    subprocess.run(["./go"],cwd=p,input=data,text=True,check=True,timeout=185)
    desc=(p/"describe").read_bytes().splitlines()
    A=np.fromfile(p/"mat",dtype=np.uint8).reshape(len(desc),-1)
n=len(A);full=(1<<(6*n))-1
# Transpose in blocks to avoid materializing a Boolean matrix of library size.
columns=[]
for j in range(0,A.shape[1],8):
    unpack=np.unpackbits(A[:,j:j+8],axis=1,bitorder="little")
    packed=np.packbits(unpack,axis=0,bitorder="little").T
    columns.extend(int.from_bytes(x.tobytes(),"little") for x in packed)
freq=np.array([x.bit_count() for x in columns],dtype=np.int64)[pm].sum(axis=0)
from functools import lru_cache
@lru_cache(None)
def incidence(q):
    ans=0
    for k in reversed(range(6)):ans=(ans<<n)|columns[pm[k,q]]
    return ans
@lru_cache(None)
def passes(i):
    k,j=divmod(i,n)
    return np.unpackbits(A[j],bitorder="little")[pm[k]].astype(bool)

# Under the current witness rectangles only inclusion-minimal availability
# vectors need be tested at each site. Enumerate them with a dominance cover.
def minimal(qs):
    bits=[incidence(int(q)) for q in qs]
    rem=full;out=[]
    while rem:
        U=rem
        for b in bits:
            diff=U&~b
            if diff:U=diff
        i=(U&-U).bit_length()-1
        flags=passes(i)[qs] if len(qs) else []
        s=0;sup=full
        for j,flag in enumerate(flags):
            if flag:s|=1<<j;sup&=bits[j]
        rem&=~sup
        out.append((s,i))
    return out

def check_full(S,pieces):
    G=nx.Graph();ends={}
    for v in P:
        if v not in S:G.add_node((v,0));ends[v]=[(v,0)]*3;continue
        pi,h=divmod(pieces[S.index(v)],n)
        rem,*row=map(int,desc[h].split())
        ports=[j for j in range(len(row)) if row[rem]>>j&1]
        ends[v]=[(v,ports[j]) for j in per[pi]]
        for j,a in enumerate(row):
            if j==rem:continue
            G.add_node((v,j))
            for k in range(j):
                if k!=rem and a>>k&1:G.add_edge((v,j),(v,k))
    for u,v in P.edges:G.add_edge(ends[u][N[u].index(v)],ends[v][N[v].index(u)])
    G=nx.convert_node_labels_to_integers(G,ordering="sorted")
    assert nx.is_connected(G) and all(d==3 for _,d in G.degree())
    f=[]
    for i in G:
        lits=[4*i+j+1 for j in range(4)]
        f.append(lits);f.extend([-u,-v] for u,v in combinations(lits,2))
    for i,ds in nx.all_pairs_shortest_path_length(G,cutoff=3):
        for j,ell in ds.items():
            if j>i:
                for t,r in enumerate((1,1,2,3)):
                    if ell<=r:f.append([-4*i-t-1,-4*j-t-1])
    with Solver(name="g4",bootstrap_with=f) as s:ok=s.solve()
    print("full graph SAT",ok,"graph6",nx.to_graph6_bytes(G,header=False).strip(),flush=True)
    if not ok:
        print("CANDIDATE edges",sorted(tuple(sorted(e)) for e in G.edges()),flush=True)
        for solver in ("m22","cadical195"):
            with Solver(name=solver,bootstrap_with=f) as s:assert not s.solve()
        raise SystemExit

for S,B in zip(sites,boxes):
    start=time.monotonic()
    weight=np.log(np.maximum(1,freq[B])).sum(axis=1)
    order=np.argsort(-weight,kind="stable")
    B=B[order]
    chosen=[]
    for step in range(300):
        selected=B[np.array(chosen,dtype=int)]
        groups=[minimal(selected[:,j]) for j in range(3)]
        hole=next(((i,j,k) for a,i in groups[0] for b,j in groups[1]
                   for c,k in groups[2] if not(a&b&c)),None)
        if hole is None:
            print("CERTIFIED",S,"all", (6*n)**3, "rectangles",len(chosen),
                  "minimal group counts",list(map(len,groups)),"seconds",round(time.monotonic()-start,1),flush=True)
            print("certificate indices in lexicographically sorted rectangles",list(map(int,order[chosen])),flush=True)
            break
        ok=np.ones(len(B),dtype=bool)
        for i,j in enumerate(hole):ok &= passes(j)[B[:,i]]
        good=np.flatnonzero(ok)
        if not len(good):
            print("no conservative D-free rectangle",S,[(desc[h%n],per[h//n]) for h in hole],flush=True)
            check_full(S,hole);break
        chosen.append(int(good[0]))
        if (step+1)%25==0:print("orbit",S,"witnesses",step+1,"group sizes",list(map(len,groups)),flush=True)
        if time.monotonic()-start>42:
            print("partial orbit",S,"witnesses",len(chosen),flush=True);break
```
