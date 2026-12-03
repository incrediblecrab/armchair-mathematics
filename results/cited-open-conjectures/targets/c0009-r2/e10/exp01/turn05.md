```python
import itertools as it
import json
import math
import shutil
import subprocess
import tempfile
import time
from collections import Counter
from pathlib import Path

import networkx as nx

# Order-independent pruning before clique-seeded insertion. F(S,x) is a
# LOWER bound on the red traversal rank starting at an extreme vertex of
# class x, among valid orders of the twin multiset S; 14 means impossible.
# Both extremes must pass, using their two endpoint-deleted suborders.
src = r"""
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <vector>
using B=unsigned char;
using Row=std::array<B,12>;
int main(){
    int s,K;
    while(scanf("%d%d",&s,&K)==2){
        int w[12],rad[12],red[12],P=1;
        for(int i=0;i<s;i++){
            if(scanf("%d%d",w+i,red+i)!=2)return 2;
            rad[i]=P; P*=w[i]+1;
        }
        const int bad=K+1;
        std::vector<Row> f(P);
        int a[12]={}, num=0;
        for(int id=1;id<P;id++){
            for(int j=0;j<s;j++){
                if(a[j]<w[j]){++a[j];++num;break;}
                num-=a[j];a[j]=0;
            }
            Row &v=f[id];v.fill(bad);
            int active[12],cnt=0; const Row* d[12];
            for(int x=0;x<s;x++)if(a[x]){
                active[cnt++]=x;d[x]=&f[id-rad[x]];
            }
            if(num==1){v[active[0]]=1;continue;}
            int blue=0;
            for(int i=0;i<cnt;i++){
                int x=active[i];
                for(int j=0;j<i;j++){
                    int y=active[j];
                    if(!(red[x]>>y&1))blue+=a[x]*a[y];
                }
            }
            if(num>K && 2*blue<(num-K)*(num-K+1))continue;
            Row floor{};
            for(int i=0;i<cnt;i++){
                int x=active[i]; const Row &z=*d[x];bool any=false;
                for(int j=0;j<cnt;j++){
                    int y=active[j];
                    if(y==x && a[x]==1)continue;
                    any|=(z[y]<bad);
                    floor[y]=std::max(floor[y],z[y]);
                }
                if(!any)goto endstate;
            }
            for(int i=0;i<cnt;i++){
                int x=active[i];
                if(floor[x]>=bad)continue;
                for(int j=0;j<=i;j++){
                    int y=active[j];
                    if((x==y&&a[x]<2)||floor[y]>=bad)continue;
                    int r=(*d[y])[x],l=(*d[x])[y];
                    if(red[x]>>y&1){
                        if(r>=K||l>=K)continue;
                        int old=r;r=std::max(r,l+1);l=std::max(l,old+1);
                    }else if(r>K||l>K)continue;
                    v[x]=std::min<int>(v[x],std::max<int>(r,floor[x]));
                    v[y]=std::min<int>(v[y],std::max<int>(l,floor[y]));
                }
            }
            endstate:;
        }
        const Row &v=f.back();int m=*std::min_element(v.begin(),v.begin()+s);
        printf("%d %d",m,P);
        if(m>K){
            int best=P-1,bn=100;
            for(int id=1;id<P;id++){
                if(*std::min_element(f[id].begin(),f[id].begin()+s)<=K)continue;
                int n=0;
                for(int j=0;j<s;j++)n+=id/rad[j]%(w[j]+1);
                if(n<bn){bn=n;best=id;}
            }
            for(int i=0;i<s;i++)printf(" %d",best/rad[i]%(w[i]+1));
        }else for(int i=0;i<s;i++)printf(" %d",int(v[i]));
        puts("");fflush(stdout);
    }
}
"""

catalogue = Path("/tmp/marked32-two-T-zoixmds9.json")
if catalogue.is_file():
    import hashlib
    raw=catalogue.read_bytes()
    assert hashlib.sha256(raw).hexdigest()=="3ece6ff219c18d8059c3dd85cea0f27e8981e12305f33f75fffcbd2fe23005e6"
    recs=json.loads(raw)
else:
    es=[[(0,2),(0,3),(1,2),(1,4),(3,4)],
        [(0,3),(0,4),(0,5),(0,6),(1,3),(1,5),(1,7),(2,3),(2,4),(2,8),(4,7),(5,8),(6,7),(6,8)],
        [(0,4),(0,5),(0,6),(0,7),(1,4),(1,6),(1,8),(2,4),(2,5),(2,9),(3,4),(3,8),(3,9),(5,8),(6,9),(7,8),(7,9)],
        [(0,3),(0,4),(0,5),(1,3),(1,4),(1,6),(2,3),(2,6),(2,7),(4,7),(5,6),(5,7)]]
    import numpy as np
    def comp(n,k):
        for c in it.combinations(range(1,n),k-1):
            yield tuple(y-x for x,y in zip((0,)+c,c+(n,)))
    recs=[]
    for cid,e in enumerate(es):
        g=nx.Graph(e);s=len(g)
        adj=nx.to_numpy_array(g,nodelist=range(s),dtype=np.int16)
        cl=list(nx.find_cliques(nx.complement(g)))
        aut=[tuple(f[j] for j in range(s)) for f in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
        seen,ps=set(),set()
        for u,v in e:
            if tuple(sorted((u,v))) in seen:continue
            seen.update(tuple(sorted((f[u],f[v]))) for f in aut)
            A,B=tuple(sorted(g[u])),tuple(sorted(g[v]))
            T=tuple(sorted(set(g)-set(A)-set(B)))
            if not 1<=len(T)<=2:continue
            b=np.array(list(comp(13,len(B))),np.int16)
            w=np.zeros((len(b),s),np.int16);w[:,B]=b
            for a,t in it.product(comp(13,len(A)),comp(6,len(T))):
                w[:,A],w[:,T]=a,t
                d=w@adj
                ok=((w*d).sum(1)>=380)&(d.max(1)<=13)
                for q in cl:ok &= w[:,q].sum(1)<=13
                for row in w[ok].tolist():ps.add(min(tuple(row[j] for j in f) for f in aut))
        recs.append(dict(cid=cid,edges=e,profiles=sorted(ps)))
    assert [len(r['profiles']) for r in recs]==[1,243,1074,302]

with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    (path/"ends.cpp").write_text(src)
    exe=str(path/"ends")
    subprocess.run([shutil.which("clang++") or shutil.which("g++"),"-O3","-std=c++17",
                    str(path/"ends.cpp"),"-o",exe],check=True)
    proc=subprocess.Popen([exe],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
    def solve(w,red,k):
        proc.stdin.write(" ".join(map(str,[len(w),k]+[t for p in zip(w,red) for t in p]))+"\n")
        proc.stdin.flush()
        m,states,*details=map(int,proc.stdout.readline().split())
        return m,states,tuple(details)
    # Check bounds against exact minima over valid orders on small graphs.
    small=0
    for bits in range(64):
        e={p for i,p in enumerate(it.combinations(range(4),2)) if bits>>i&1}
        red=[sum(1<<j for j in range(4) if tuple(sorted((i,j))) not in e) for i in range(4)]
        w=(2,1,1,1)
        for k in (3,4):
            expected=[k+1]*4
            for p in set(it.permutations([0,0,1,2,3])):
                L,R={},{}
                for d in range(5):
                    for i in range(5-d):
                        j=i+d
                        if not d:L[i,j]=R[i,j]=1;continue
                        x,y=R[i,j-1],L[i+1,j]
                        L[i,j],R[i,j]=(max(y,x+1),max(x,y+1)) if red[p[i]]>>p[j]&1 else (y,x)
                if max(max(L.values()),max(R.values()))<=k:
                    expected[p[0]]=min(expected[p[0]],R[0,4])
            m,_,det=solve(w,red,k)
            lower=det if m<=k else (k+1,)*4
            assert all(x<=y for x,y in zip(lower,expected)),(e,k,lower,expected)
            small+=1
    print("verified lower-bound direction on",small,"small instances",flush=True)

    info={}
    for rec in recs:
        cid=rec['cid'];g=nx.Graph(rec["edges"]);s=len(g)
        info[cid]=dict(red=[sum(1<<j for j in range(s) if not g.has_edge(i,j)) for i in range(s)],
            aut=[tuple(f[j] for j in range(s)) for f in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()],
            obs=set(),done=set(),rows=list(map(tuple,rec["profiles"])))
    jobs=[]
    for cid,q in info.items():
        g=nx.Graph(recs[cid]["edges"])
        rows=sorted(q["rows"],key=lambda w:(-sum(w[i]*w[j] for i,j in g.edges),
                                            math.prod(x+1 for x in w),w))
        # Sample across densities, as well as trying the densest profile.
        byround=[rows[0]]+list(dict.fromkeys(rows[(i*317)%len(rows)] for i in range(len(rows))))
        for j,w in enumerate(dict.fromkeys(byround)):jobs.append((j,cid,w))
    jobs.sort()
    begin=time.monotonic()
    totals=Counter()
    for j,cid,w in jobs:
        q=info[cid]
        if any(all(a<=b for a,b in zip(o,w)) for o in q["obs"]):
            totals[cid,"dominated"]+=1
            continue
        if time.monotonic()-begin>254:break
        m,num,det=solve(w,q["red"],13)
        q["done"].add(w)
        totals[cid,"direct" if m>13 else "undecided"]+=1
        if m>13:
            for f in q["aut"]:q["obs"].add(tuple(det[i] for i in f))
        if j<3 or len(q["done"])%50==0:
            print("core",cid,"profile",w,"states",num,
                  ("impossible; obstruction" if m>13 else "relaxation only; endpoint bounds"),
                  det,"tested",len(q["done"]),flush=True)
    proc.stdin.close()
    assert proc.wait()==0
    for cid,q in info.items():
        covered=sum(any(all(a<=b for a,b in zip(o,w)) for o in q["obs"]) for w in q["rows"])
        print("CORE",cid,"total",len(q["rows"]),"direct",totals[cid,"direct"],
              "certified impossible including dominance",covered,
              "direct unresolved",totals[cid,"undecided"],"obstruction orbit members",len(q["obs"]),flush=True)
```

