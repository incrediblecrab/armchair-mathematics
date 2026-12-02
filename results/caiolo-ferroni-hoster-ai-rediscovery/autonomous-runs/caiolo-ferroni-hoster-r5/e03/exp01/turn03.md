```python
import ctypes as ct
import functools, json, math, shutil, subprocess, tempfile, time
from pathlib import Path
from collections import Counter, defaultdict
from fractions import Fraction
import networkx as nx
import numpy as np
import sympy as sp

start = time.monotonic()
tmp = tempfile.TemporaryDirectory(prefix="signed_cubic_")
libpath = str(Path(tmp.name)/"flatdp.so")
src = r'''
#include <algorithm>
#include <array>
#include <climits>
#include <vector>
using namespace std;
using I = __int128;
using Row = array<long long,13>;
struct Group {int mask, maxj=0; vector<Row> a;};
int pc(int x){return __builtin_popcount((unsigned)x);}
extern "C" int calc(int m, int ns, const int *supp, long long *out){
    int N=1<<m, E=N-1;
    vector<int> core(N), id(N,-1);
    vector<unsigned char> flat(N,1), rk(N);
    for(int i=0;i<ns;++i) core[supp[i]]=supp[i];
    for(int b=1;b<N;b*=2)
        for(int i=0;i<N;i+=2*b)
            for(int j=i;j<i+b;++j) core[j+b]|=core[j];
    for(int x=1;x<N;++x){
        int b=x&-x;
        rk[x]=rk[x^b]+!(core[x]&b);
        for(int a=core[x];a;a&=a-1) flat[x^(a&-a)]=0;
    }
    int R=rk[E], nf=0;
    if(R>12) return -1;
    long long mu=0;
    vector<Group> gs;
    for(int x=0;x<N;++x){
        if(rk[x]==R) mu+=((pc(x)+R)%2 ? -1 : 1);
        if(!flat[x]) continue;
        ++nf;
        int c=core[x];
        if(c==x){id[c]=gs.size(); gs.push_back(Group{c});}
        if(id[c]<0) return -2;
        auto &g=gs[id[c]];
        g.maxj=max(g.maxj,pc(c^x));
    }
    out[13]=mu; out[14]=R;
    int bin[13][13]={};
    for(int i=0;i<=12;++i){
        bin[i][0]=bin[i][i]=1;
        for(int j=1;j<i;++j) bin[i][j]=bin[i-1][j-1]+bin[i-1][j];
    }
    vector<int> hist(13*gs.size());
    for(int u=0;u<(int)gs.size();++u){
        auto &g=gs[u]; int C=g.mask;
        vector<int> keys;
        for(int y=C;;y=(y-1)&C){
            if(flat[y]){
                int d=core[y], key=13*id[d]+pc(y^d);
                if(hist[key]++==0) keys.push_back(key);
            }
            if(!y) break;
        }
        g.a.resize(g.maxj+1);
        for(int l=0;l<=g.maxj;++l){
            int r=rk[C]+l;
            if(!r){g.a[l][0]=1;continue;}
            I sums[13][13]={}, a[13]={};
            for(int key:keys){
                int v=key/13, k=key%13, h=hist[key];
                auto &child=gs[v];
                for(int j=0;j<=l;++j){
                    if(v==u && j==l) continue;
                    int p=rk[child.mask]+k+j;
                    if(p>=r || k+j>child.maxj) return -3;
                    long long mult=(long long)h*bin[l][j];
                    for(int i=0;i<=p;++i)
                        sums[p][i]+=(I)mult*child.a[k+j][i];
                }
            }
            // a(X)=(-1)^rk(X) F*_{0X}; Proposition 4.6.
            for(int p=0;p<r;++p)
                for(int i=0;i<=p;++i)
                    for(int j=0;j<=r-p;++j) a[i+j]-=sums[p][i];
            for(int i=0;i<=r;++i){
                if(a[i]>LLONG_MAX || a[i]<LLONG_MIN) return -4;
                g.a[l][i]=(long long)a[i];
            }
            if(C==core[E] && l==pc(E^C)){
                // H*_{0E}=(-1)^r sum_{Y<=E} a(Y) x^{r-rk(Y)}.
                for(int p=0;p<r;++p)
                    for(int i=0;i<=p;++i) a[i+r-p]+=sums[p][i];
                for(int i=0;i<=r;++i){
                    I h=(r%2 ? -a[i] : a[i]);
                    if(h<0 || h>LLONG_MAX) return -5;
                    out[i]=(long long)h;
                }
            }
        }
        for(int key:keys) hist[key]=0;
    }
    return nf;
}
'''
cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
assert cc, "No native compiler; use the NumPy engine in a self-contained batch."
subprocess.run([cc,"-O3","-shared","-fPIC","-std=c++17","-x","c++","-","-o",libpath],
               input=src,text=True,check=True)
calc = ct.CDLL(libpath).calc
calc.argtypes = [ct.c_int,ct.c_int,np.ctypeslib.ndpointer(np.int32,1,"C"),
                 np.ctypeslib.ndpointer(np.int64,1,"C")] if False else [
    ct.c_int,ct.c_int,np.ctypeslib.ndpointer(dtype=np.int32,ndim=1,flags="C_CONTIGUOUS"),
    np.ctypeslib.ndpointer(dtype=np.int64,ndim=1,flags="C_CONTIGUOUS")]
calc.restype = ct.c_int

@functools.lru_cache(None)
def digits(k):
    return ((np.arange(3**k)[:,None]//(3**np.arange(k)))%3).astype(np.int16)

def gamma(n,E,neg):
    m=len(E)
    A=np.zeros((n,m),dtype=np.int16)
    for i,(u,v) in enumerate(E):
        A[u,i],A[v,i]=1,1 if neg>>i&1 else 2
    piv=[]
    for j in range(m):
        k=len(piv)
        nz=np.flatnonzero(A[k:,j])
        if not len(nz): continue
        h=k+int(nz[0])
        A[[k,h]]=A[[h,k]]
        A[k]=(A[k]*A[k,j])%3
        c=A[:,j].copy()
        c[k]=0
        A=(A-c[:,None]*A[k])%3
        piv.append(j)
    r=len(piv)
    free=sorted(set(range(m))-set(piv))
    ds=digits(len(free))
    W=np.empty((len(ds),m),dtype=np.int16)
    W[:,free]=ds
    W[:,piv]=(-ds @ A[:r,free].T)%3
    supp=(W!=0).astype(np.int32) @ (1<<np.arange(m,dtype=np.int32))
    out=np.zeros(15,dtype=np.int64)
    nf=calc(m,len(supp),supp,out)
    assert nf>0,(nf,n,neg)
    h=list(map(int,out[:r]))
    assert out[14]==r and out[r]==0 and h==h[::-1] and h[0]==out[13]>0
    g=[]
    for k in range((r-1)//2+1):
        g.append(h[k]-sum(a*math.comb(r-1-2*i,k-i) for i,a in enumerate(g)))
    return r,nf,tuple(g)

x=sp.Symbol("x")
@functools.lru_cache(None)
def sturm(g):
    p=sp.Poly.from_list(g[::-1],x,domain=sp.QQ).sqf_part()
    fs=p.sturm()
    def V(values):
        s=[v>0 for v in values if v!=0]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return p.degree(),V([f.LC()*(-1)**f.degree() for f in fs]),V([f.eval(0) for f in fs]),V([f.LC() for f in fs])

def edges(G):
    return sorted(tuple(sorted(e)) for e in G.edges())

def orbits(G):
    E=edges(G)
    ix={e:i for i,e in enumerate(E)}
    uf=nx.utils.UnionFind()
    tree=nx.Graph()
    chords=[]
    for i,(u,v) in enumerate(E):
        if uf[u]==uf[v]: chords.append(i)
        else:
            tree.add_edge(u,v)
            uf.union(u,v)
    cb={e:1<<j for j,e in enumerate(chords)}
    cycles=[]
    for i in chords:
        p=nx.shortest_path(tree,*E[i])
        cycles.append([i]+[ix[tuple(sorted(e))] for e in zip(p,p[1:])])
    q=1<<len(chords)
    images=[set() for _ in range(q)]
    for perm in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter():
        ei=[ix[tuple(sorted((perm[u],perm[v])))] for u,v in E]
        rows=[sum(cb.get(ei[j],0) for j in c) for c in cycles]
        for s in range(q):
            images[s].add(sum(((s&b).bit_count()%2)<<j for j,b in enumerate(rows)))
    reps=[(s,len(im)) for s,im in enumerate(images) if s==min(im)]
    assert sum(k for s,k in reps)==q
    return E,chords,reps

def ladder(n):
    G=nx.cycle_graph(n)
    G.add_edges_from((i,i+n//2) for i in range(n//2))
    return G

def census(n,seeds):
    # Close under simple 2-switches, retaining disconnected intermediates.
    bins=defaultdict(list)
    queue=[]
    conn=[]
    def admit(es):
        A=np.zeros((n,n),dtype=np.int32)
        u,v=np.asarray(es).T
        A[u,v]=A[v,u]=1
        power=A@A
        ds=[]
        for _ in range(7):
            power=power@A
            ds.append(power.diagonal().tolist())
        colors=list(zip(*ds))
        key=tuple(sorted(colors))
        G=nx.Graph()
        G.add_nodes_from((i,{"c":colors[i]}) for i in range(n))
        G.add_edges_from(es)
        for H in bins[key]:
            if hasattr(nx,"vf2pp_is_isomorphic"):
                same=nx.vf2pp_is_isomorphic(G,H,node_label="c")
            else:
                same=nx.is_isomorphic(G,H,node_match=lambda a,b:a["c"]==b["c"])
            if same: return
        bins[key].append(G)
        queue.append(G)
        if nx.is_connected(G): conn.append(G)
    for G in seeds: admit(edges(G))
    for G in queue:
        E=edges(G)
        for i,(a,b) in enumerate(E):
            for j,(c,d) in enumerate(E[:i]):
                if a in (c,d) or b in (c,d): continue
                for u,v in ((c,d),(d,c)):
                    if G.has_edge(a,u) or G.has_edge(b,v): continue
                    admit(E[:j]+E[j+1:i]+E[i+1:]+[(a,u),(b,v)])
    return conn,len(queue)

assert gamma(4,[(0,1),(0,3),(1,2),(2,3)],0)==(3,12,(3,5))
P=nx.petersen_graph()
ee,ch,rr=orbits(P)
assert gamma(10,ee,0)==(9,8581,(704,163446,2450349,5165971,906750))
assert gamma(10,ee,1<<ch[0])==(10,11700,(328,169900,4736771,20312106,12502714))
print("Independent cyclic-flat augmented-kernel DP agrees on U3,4 and both Petersen controls.",flush=True)

def common_cuts(records):
    # Search for a common alternating-sign certificate, minimizing denominator first.
    for r in sorted(set(row[0] for row in records)):
        gs=list({row[1] for row in records if row[0]==r})
        d=(r-1)//2
        pts=sorted({-Fraction(j,8)*Fraction(2)**k for k in range(-19,7) for j in range(8,16)}|{Fraction(0)})
        bands=[[] for _ in range(d+1)]
        last=None
        band=-1
        for z in pts:
            a,b=z.as_integer_ratio()
            vals=[sum(v*a**i*b**(d-i) for i,v in enumerate(g)) for g in gs]
            sg=1 if min(vals)>0 else -1 if max(vals)<0 else 0
            if not sg: continue
            if sg!=last:
                band+=1
                last=sg
            if band<=d: bands[band].append((z,min(sg*v for v in vals)))
        if band==d:
            chosen=[min(group,key=lambda z:(z[0].denominator,abs(z[0].numerator))) for group in bands]
            print("rank",r,"distinct gamma vectors",len(gs),"common (cut,signed integer minimum)",
                  [(str(z),v) for z,v in chosen],flush=True)

records=[]
hist=Counter()
last=None
for n,seeds in [(10,[P,nx.circular_ladder_graph(5),ladder(10)]),
                (12,[nx.circular_ladder_graph(6),ladder(12)])]:
    gs,total=census(n,seeds)
    codes=[nx.to_graph6_bytes(G,header=False).decode().strip() for G in gs]
    print("CENSUS",n,len(gs),"connected of",total,"graph6 in processing order:",repr(codes),flush=True)
    assert len(gs)=={10:19,12:85}[n]
    for i,G in enumerate(gs):
        ee,ch,reps=orbits(G)
        for s,mult in reps:
            if time.monotonic()-start>267:
                print("TIME checkpoint: first unprocessed (n,index,sign)",n,i,s,flush=True)
                break
            neg=sum(1<<e for j,e in enumerate(ch) if s>>j&1)
            r,nf,g=gamma(n,ee,neg)
            st=sturm(g)
            assert r==n-(s==0)
            if st[0]!=st[1]-st[2]:
                print("CANDIDATE",n,i,s,[(u,v,-1 if neg>>j&1 else 1) for j,(u,v) in enumerate(ee)],
                      "rank,flats,gamma,Sturm",r,nf,g,st,flush=True)
                raise SystemExit
            hist[r,st]+=mult
            records.append((r,g))
        else:
            last=(n,i)
            if i%10==0 or i==len(gs)-1:
                print("finished",last,"elapsed",round(time.monotonic()-start,1),flush=True)
            continue
        break
    if time.monotonic()-start>267: break
print("LAST completely processed",last,"orbit representatives",len(records),
      "weighted (rank,(sqf degree,V-,V0,V+))",dict(hist),flush=True)
common_cuts(records)
```
