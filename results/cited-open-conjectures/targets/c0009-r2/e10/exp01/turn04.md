```python
import itertools as it
import json
import math
import shutil
import subprocess
import tempfile
from pathlib import Path

import networkx as nx
import numpy as np

catalogue = Path("/tmp/marked32-two-T-zoixmds9.json")
if catalogue.is_file():
    import hashlib
    raw = catalogue.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == "3ece6ff219c18d8059c3dd85cea0f27e8981e12305f33f75fffcbd2fe23005e6"
    records = json.loads(raw)
else:
    # Reconstruct the same unmarked profiles using a marked edge on each core.
    edges = [
        [(0,2),(0,3),(1,2),(1,4),(3,4)],
        [(0,3),(0,4),(0,5),(0,6),(1,3),(1,5),(1,7),(2,3),(2,4),(2,8),(4,7),(5,8),(6,7),(6,8)],
        [(0,4),(0,5),(0,6),(0,7),(1,4),(1,6),(1,8),(2,4),(2,5),(2,9),(3,4),(3,8),(3,9),(5,8),(6,9),(7,8),(7,9)],
        [(0,3),(0,4),(0,5),(1,3),(1,4),(1,6),(2,3),(2,6),(2,7),(4,7),(5,6),(5,7)]]
    def comp(n,k):
        for cuts in it.combinations(range(1,n),k-1):
            yield tuple(y-x for x,y in zip((0,)+cuts,cuts+(n,)))
    records = []
    for cid, es in enumerate(edges):
        g = nx.Graph(es)
        s = len(g)
        adj = nx.to_numpy_array(g,nodelist=range(s),dtype=np.int16)
        cl = list(nx.find_cliques(nx.complement(g)))
        perms = [tuple(f[j] for j in range(s)) for f in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
        seen, ps = set(), set()
        for u,v in es:
            if tuple(sorted((u,v))) in seen:
                continue
            seen.update(tuple(sorted((f[u],f[v]))) for f in perms)
            A,B = tuple(sorted(g[u])),tuple(sorted(g[v]))
            T = tuple(sorted(set(g)-set(A)-set(B)))
            if not 1<=len(T)<=2:
                continue
            wa,wb,wt = [list(comp(n,len(z))) for n,z in [(13,A),(13,B),(6,T)]]
            b = np.asarray(wb,dtype=np.int16)
            w = np.zeros((len(b),s),np.int16)
            w[:,B] = b
            for a,t in it.product(wa,wt):
                w[:,A],w[:,T] = a,t
                d = w @ adj
                ok = ((d*w).sum(1)>=380) & (d.max(1)<=13)
                for q in cl:
                    ok &= w[:,q].sum(1)<=13
                for row in w[ok].tolist():
                    ps.add(min(tuple(row[j] for j in f) for f in perms))
        records.append(dict(cid=cid,edges=es,profiles=sorted(ps)))
    assert [len(r['profiles']) for r in records]==[1,243,1074,302]

# Generate a small red clique cover for each core. Two labels intersect
# in a cover bit iff their edge is red, including distinct twins.
def red_masks(g):
    qs = list(nx.find_cliques(nx.complement(g)))
    need = {(i,j) for i in g for j in g if i<=j and not g.has_edge(i,j)}
    cov = [{(i,j) for i in q for j in q if i<=j} for q in qs]
    sel = []
    while need:
        k = max(range(len(qs)), key=lambda k: len(need & cov[k]))
        assert need & cov[k]
        need -= cov[k]
        sel.append(qs[k])
    assert len(sel)<=16
    return [sum(1<<j for j,q in enumerate(sel) if i in q) for i in range(len(g))]

src = r"""
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <stdexcept>
using B=unsigned short;
using V=B __attribute__((vector_size(64)));
using W=std::array<B,64>;
using U=unsigned long long;
static int s,sz[16],bound;
static B lab[16];
static U trials,full[16];
static std::chrono::steady_clock::time_point deadline;
static inline V load(const B*p){V a;std::memcpy(&a,p,sizeof(a));return a;}
static inline bool fit(const W&w,int n){
    if(n<=13)return true;
    const V v=load(w.data());V l=(v^v)+1,r=l;
    for(int d=1;d<n;d++){
        V y=__builtin_shufflevector(l,l,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,
                                          17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0);
        V red=((v&load(w.data()+d))!=0);
        V a=(r+1)&red,b=(y+1)&red;
        l=(y>a)?y:a;r=(r>b)?r:b;
        if(d>=13&&(l[0]>13||r[n-1-d]>13))return false;
    }
    return true;
}
static inline W ins(const W&w,int n,int pos,int k,B x){
    W t=w;
    std::memmove(t.data()+pos+k,t.data()+pos,(n-pos)*sizeof(B));
    std::fill_n(t.data()+pos,k,x);
    return t;
}
static inline bool test(const W&w,int n){
    if((++trials&131071)==0&&std::chrono::steady_clock::now()>=deadline)throw 1;
    return fit(w,n);
}
static void layer(const W&,int,int);
struct Gaps{
    int n,h,cap[33]{},tail[34]{};
    void walk(const W&w,int g,int used){
        if(used==sz[h]){full[h]++;layer(w,n+used,h+1);return;}
        if(g>n||used+tail[g]<sz[h])return;
        int low=std::max(0,sz[h]-used-tail[g+1]);
        if(low==0)walk(w,g+1,used);
        for(int k=std::max(1,low);k<=std::min(sz[h]-used,cap[g]);k++){
            W v=ins(w,n+used,g+used,k,lab[h]);
            if(used&&!test(v,n+used+k))break;
            walk(v,g+1,used+k);
        }
    }
};
static void layer(const W&w,int n,int h){
    if(h==s){
        std::printf("HIT ");
        for(int j=0;j<n;j++)
            for(int i=0;i<s;i++)if(w[j]==lab[i])std::printf("%x",i);
        std::puts("");throw 2;
    }
    Gaps g;g.n=n;g.h=h;
    for(int j=n;j>=0;j--){
        for(int k=1;k<=sz[h];k++){
            if(!test(ins(w,n,j,k,lab[h]),n+k))break;
            g.cap[j]=k;
        }
        g.tail[j]=g.tail[j+1]+g.cap[j];
    }
    if(g.tail[0]>=sz[h])g.walk(w,0,0);
}
int main(){
    int ms;
    while(std::scanf("%d%d%d",&s,&bound,&ms)==3){
        for(int j=0;j<s;j++){unsigned k;if(std::scanf("%d%u",sz+j,&k)!=2)return 2;lab[j]=k;}
        trials=0;std::fill_n(full,16,0);
        W w{};int n=0;
        for(int j=0;j<bound;j++)for(int k=0;k<sz[j];k++)w[n++]=lab[j];
        std::sort(w.begin(),w.begin()+n);
        if(n!=13)return 3;
        int status=0;
        deadline=std::chrono::steady_clock::now()+std::chrono::milliseconds(ms);
        try{
            do{
                if(std::lexicographical_compare(w.rend()-n,w.rend(),w.begin(),w.begin()+n))continue;
                full[bound-1]++;layer(w,n,bound);
            }while(std::next_permutation(w.begin(),w.begin()+n));
        }catch(int k){status=k;}
        std::printf("%s %llu",status==2?"SAT":status==1?"UNKNOWN":"EXHAUSTED",trials);
        for(int j=bound-1;j<s;j++)std::printf(" %llu",full[j]);
        std::puts("");std::fflush(stdout);
    }
}
"""

# Pick a 13-clique with few seed words; grow the tightest red extension
# first. This controls search order only, not pruning or acceptance.
def plan(w,masks):
    s=len(w)
    cliques=[]
    for comb in it.chain.from_iterable(it.combinations(range(s),r) for r in range(1,s+1)):
        if sum(w[i] for i in comb)!=13 or any(not(masks[i]&masks[j]) for i,j in it.combinations(comb,2)):
            continue
        words=math.factorial(13)//math.prod(math.factorial(w[i]) for i in comb)
        cliques.append((words,comb))
    words,seed=min(cliques)
    p=list(seed)
    while len(p)<s:
        def score(j):
            n=sum(w[i] for i in p)
            r=sum(w[i] for i in p if masks[i]&masks[j])
            slack=(12-r)*w[j]-math.comb(w[j],2)
            return (slack/w[j], -w[j],j)
        p.append(min(set(range(s))-set(p),key=score))
    return words,len(seed),p

jobs=[]
for rec in records[1:]:
    g=nx.Graph(rec["edges"])
    masks=red_masks(g)
    cand=[]
    for w in rec["profiles"]:
        w=tuple(w)
        words,b,p=plan(w,masks)
        e=sum(w[i]*w[j] for i,j in g.edges)
        cand.append((e,words,w,b,p))
    print("core",rec["cid"],"seed-word range",min(x[1] for x in cand),max(x[1] for x in cand),flush=True)
    by_e=sorted(cand,key=lambda x:(-x[0],x[1],x[2]))
    easy=sorted(cand,key=lambda x:(x[1],-x[0],x[2]))
    for rank,x in enumerate(dict.fromkeys((v[2] for pair in zip(by_e,easy) for v in pair))):
        e,words,w,b,p=next(v for v in cand if v[2]==x)
        jobs.append((rank,rec["cid"],e,w,b,p,masks))
jobs.sort(key=lambda t:(t[0],t[1]))
with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    (path/"insert.cpp").write_text(src)
    exe=str(path/"insert")
    cc=shutil.which("clang++") or shutil.which("g++")
    subprocess.run([cc,"-std=c++17","-O3","-march=native",str(path/"insert.cpp"),"-o",exe],check=True)
    # A complete negative case is retained as a result; time-limited cases
    # are not. Use a short first pass to measure which cores are tractable.
    for rank,cid,e,w,b,p,masks in jobs[:48]:
        args=[len(w),b,4400]+[x for j in p for x in (w[j],masks[j])]
        result=subprocess.run([exe],input=" ".join(map(str,args))+"\n",text=True,
                              capture_output=True,check=True)
        print("core",cid,"blue",e,"weights",w,"classes",p,"seed",b,
              result.stdout.strip(),flush=True)
        if "HIT " in result.stdout:
            a=[p[int(x,16)] for x in result.stdout.split("HIT ")[1].split()[0]]
            assert [a.count(i) for i in range(len(w))]==list(w)
            blue={(i,j) for i,j in it.combinations(range(32),2) if not masks[a[i]]&masks[a[j]]}
            mask=sum(1<<i for i,pair in enumerate(it.combinations(range(32),2)) if pair in blue)
            L,R={},{}
            for d in range(32):
                for i in range(32-d):
                    j=i+d
                    if not d:L[i,j]=R[i,j]=1;continue
                    x,y=R[i,j-1],L[i+1,j]
                    L[i,j],R[i,j]=(y,x) if (i,j) in blue else (max(y,x+1),max(x,y+1))
            t=sum((i,j) in blue and (j,k) in blue and (i,k) in blue for i,j,k in it.combinations(range(32),3))
            print("CERTIFICATE",hex(mask),"ranks",max(L.values()),max(R.values()),"triangles",t,"/ 4960")
            assert t==0 and max(max(L.values()),max(R.values()))<=13
            break
```
