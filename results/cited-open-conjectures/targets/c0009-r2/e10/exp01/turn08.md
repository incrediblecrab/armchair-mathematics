```python
import hashlib
import itertools as it
import math
import shutil
import subprocess
import tempfile
import time
from collections import Counter
from pathlib import Path

import networkx as nx
import numpy as np

# Use the rank budget during order search, not just as an edge-count filter.
# For a prefix A, central hole H and suffix D, telescope over A x D.
# If I is the sum of the boundary rank ceilings entering this rectangle
# minus twice its red-edge count, then I minus the sum of its exit ranks
# is exactly the entry boundary deficits plus the rectangle's red excesses.
src = r"""
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstring>
using Clock=std::chrono::steady_clock;
using U=unsigned long long;
static int s,n,K,w[12],rem[12],red[12],gapred[12],budget,ord[12],word[32];
static int nq,Q[100],qw[100],cq[12][100],nc[12];
static U nodes,prLocal,prRect,prClique,leaves;
static Clock::time_point deadline;

struct Flank{
    int p[32]{},cap[33][33]{},prefix[33][100]{},loss[33]{};
    unsigned char first[32][32]{},last[32][32]{};
    bool append(int a,int x,int allowance){
        p[a]=x;
        first[a][a]=last[a][a]=1;
        int cost=loss[a];
        for(int i=a-1;i>=0;i--){
            int r=first[i][a-1],l=last[i+1][a];
            if(red[p[i]]>>x&1){
                cost+=std::max(0,std::abs(r-l)-1);
                int t=r;r=std::max(r,l+1);l=std::max(l,t+1);
            }
            if(std::max(l,r)>K)return false;
            first[i][a]=r;last[i][a]=l;
        }
        loss[a+1]=cost+std::min(K,a+1)-last[0][a];
        if(loss[a+1]>allowance)return false;
        for(int z=0;z<nq;z++)prefix[a+1][z]=prefix[a][z]+((Q[z]>>x)&1);
        return true;
    }
};
static Flank L,R;

static bool clique_ok(const Flank&A,int i,const Flank&D,int j,int upper){
    int x=A.p[i];
    for(int k=0;k<nc[x];k++){
        int z=cq[x][k];
        if(qw[z]-A.prefix[i][z]-D.prefix[j][z]>upper)return false;
    }
    return true;
}
static bool extend(Flank&A,int a,Flank&D,int b,int x,int ideal,int& after){
    if(!A.append(a,x,budget-D.loss[b])){prLocal++;return false;}
    A.cap[a][0]=std::min(K,n-a);
    after=ideal+A.cap[a][0];
    for(int j=0;j<b;j++){
        int t=A.cap[a][j],u=D.cap[j][a];
        if(red[x]>>D.p[j]&1){
            after-=2;
            if(t<2||u<2){prRect++;return false;}
            A.cap[a][j+1]=std::min(t,u-1);
            D.cap[j][a+1]=std::min(u,t-1);
        }else{
            A.cap[a][j+1]=t;D.cap[j][a+1]=u;
        }
        if(!clique_ok(A,a,D,j,t)||!clique_ok(D,j,A,a,u)){
            prClique++;return false;
        }
    }
    int sum=0;
    for(int h=0;h<2;h++){
        const Flank&F=h?D:A;const Flank&G=h?A:D;
        int k=h?b:a+1,j=h?a+1:b;
        for(int i=0;i<k;i++){
            int cap=F.cap[i][j],known=F.first[i][k-1];
            if(known>cap){prRect++;return false;}
            if(!clique_ok(F,i,G,j,cap)){prClique++;return false;}
            // Extending this rank through H adds nothing on blue edges.
            // Each red edge adds at most 2 plus its own excess. The edges
            // used here are all distinct and lie outside the rectangle.
            sum+=std::min(cap,known+2*gapred[F.p[i]]);
        }
    }
    if(after-sum+A.loss[a+1]+D.loss[b]>budget){prRect++;return false;}
    return true;
}
static bool valid(int a,int b){
    for(int i=0;i<a;i++)word[i]=L.p[i];
    for(int i=0;i<b;i++)word[n-1-i]=R.p[i];
    int l[32],r[32];
    std::fill_n(l,n,1);std::fill_n(r,n,1);
    for(int d=1;d<n;d++)for(int i=0;i<n-d;i++){
        int x=r[i],y=l[i+1];
        if(red[word[i]]>>word[i+d]&1){l[i]=std::max(y,x+1);r[i]=std::max(x,y+1);}
        else{l[i]=y;r[i]=x;}
        if(std::max(l[i],r[i])>K)return false;
    }
    return true;
}
static bool dfs(int a,int b,int ideal){
    nodes++;
    if((nodes&511)==0&&Clock::now()>=deadline)throw 1;
    if(a+b==n){leaves++;return valid(a,b);}
    bool left=a<=b;
    Flank&A=left?L:R;Flank&D=left?R:L;
    int h=left?a:b,j=left?b:a;
    for(int z=0;z<s;z++){
        int x=ord[z];
        if(!rem[x]||(!left&&!b&&L.p[0]>x))continue;
        rem[x]--;
        for(int i=0;i<s;i++)gapred[i]-=(red[i]>>x)&1;
        int after=0;
        bool ok=extend(A,h,D,j,x,ideal,after)&&dfs(a+left,b+!left,after);
        for(int i=0;i<s;i++)gapred[i]+=(red[i]>>x)&1;
        rem[x]++;
        if(ok)return true;
    }
    return false;
}
int main(){
    int ms;
    while(scanf("%d%d%d",&s,&K,&ms)==3){
        n=0;
        for(int i=0;i<s;i++){
            if(scanf("%d%d",w+i,red+i)!=2)return 3;
            n+=w[i];ord[i]=i;rem[i]=w[i];nc[i]=0;gapred[i]=0;
        }
        int twiceRed=0,M=0;
        for(int i=0;i<s;i++){
            for(int j=0;j<s;j++)if(red[i]>>j&1)gapred[i]+=w[j];
            twiceRed+=w[i]*(gapred[i]-1);
        }
        for(int i=0;i<n;i++)M+=std::min(i,K-1);
        budget=2*M-twiceRed;
        nq=0;
        for(int mask=1;mask<(1<<s);mask++){
            int common=(1<<s)-1,weight=0;
            for(int i=0;i<s;i++)if(mask>>i&1){common&=red[i];weight+=w[i];}
            if(common!=mask)continue;
            if(nq>=100)return 4;
            Q[nq]=mask;qw[nq]=weight;
            for(int i=0;i<s;i++)if(mask>>i&1)cq[i][nc[i]++]=nq;
            nq++;
        }
        std::sort(ord,ord+s,[](int i,int j){return w[i]>w[j]||(w[i]==w[j]&&i<j);});
        nodes=prLocal=prRect=prClique=leaves=0;
        deadline=Clock::now()+std::chrono::milliseconds(ms);
        int status=0;
        try{if(budget>=0&&dfs(0,0,0))status=2;}catch(int){status=1;}
        printf("%d %llu %llu %llu %llu %llu",status,nodes,prLocal,prRect,prClique,leaves);
        if(status==2){printf(" ");for(int i=0;i<n;i++)printf("%x",word[i]);}
        puts("");fflush(stdout);
    }
}
"""

cores = [
    [(0,2),(0,3),(1,2),(1,4),(3,4)],
    [(0,3),(0,4),(0,5),(0,6),(1,3),(1,5),(1,7),(2,3),(2,4),(2,8),(4,7),(5,8),(6,7),(6,8)],
    [(0,4),(0,5),(0,6),(0,7),(1,4),(1,6),(1,8),(2,4),(2,5),(2,9),(3,4),(3,8),(3,9),(5,8),(6,9),(7,8),(7,9)],
    [(0,3),(0,4),(0,5),(1,3),(1,4),(1,6),(2,3),(2,6),(2,7),(4,7),(5,6),(5,7)]]

def comp(n,k):
    for cuts in it.combinations(range(1,n),k-1):
        yield tuple(b-a for a,b in zip((0,)+cuts,cuts+(n,)))

def catalogue(es):
    g=nx.Graph(es);s=len(g)
    adj=nx.to_numpy_array(g,nodelist=range(s),dtype=np.int16)
    qs=list(nx.find_cliques(nx.complement(g)))
    aut=[tuple(f[i] for i in range(s)) for f in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
    seen=set();rows=set()
    for u,v in es:
        if tuple(sorted((u,v))) in seen:continue
        seen.update(tuple(sorted((f[u],f[v]))) for f in aut)
        A,B=tuple(sorted(g[u])),tuple(sorted(g[v]))
        T=tuple(sorted(set(g)-set(A)-set(B)))
        if not 1<=len(T)<=2:continue
        wb=np.array(list(comp(13,len(B))),np.int16)
        weights=np.zeros((len(wb),s),np.int16);weights[:,B]=wb
        for a,t in it.product(comp(13,len(A)),comp(6,len(T))):
            weights[:,A],weights[:,T]=a,t
            d=weights@adj
            ok=((weights*d).sum(1)>=380)&(d.max(1)<=13)
            for q in qs:ok&=weights[:,q].sum(1)<=13
            for w in weights[ok].tolist():
                rows.add(min(tuple(w[j] for j in f) for f in aut))
    return rows

def redmask(s,es):
    blue=set(map(lambda e:tuple(sorted(e)),es))
    return tuple(sum(1<<j for j in range(s) if tuple(sorted((i,j))) not in blue) for i in range(s))

def certify(p,red):
    n=len(p);L={};R={};blue=set()
    for d in range(n):
        for i in range(n-d):
            j=i+d
            if not d:L[i,j]=R[i,j]=1;continue
            x,y=R[i,j-1],L[i+1,j]
            if red[p[i]]>>p[j]&1:L[i,j],R[i,j]=max(y,x+1),max(x,y+1)
            else:L[i,j],R[i,j]=y,x;blue.add((i,j))
    return max(L.values()),max(R.values()),blue

with tempfile.TemporaryDirectory() as td:
    path=Path(td);(path/"rect.cpp").write_text(src)
    exe=str(path/"rect")
    subprocess.run([shutil.which("clang++") or shutil.which("g++"),"-std=c++17","-O3",
                    str(path/"rect.cpp"),"-o",exe],check=True)
    proc=subprocess.Popen([exe],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
    def run(w,red,k,ms):
        args=[len(w),k,ms]+[t for z in zip(w,red) for t in z]
        proc.stdin.write(" ".join(map(str,args))+"\n");proc.stdin.flush()
        out=proc.stdout.readline().split()
        status,*c=map(int,out[:6])
        if status==2:
            p=tuple(int(x,16) for x in out[6])
            assert tuple(p.count(i) for i in range(len(w)))==w
            l,r,blue=certify(p,red)
            assert max(l,r)<=k
            if len(p)==32:
                mask=sum(1<<j for j,e in enumerate(it.combinations(range(32),2)) if e in blue)
                triangles=sum((i,j) in blue and (i,h) in blue and (j,h) in blue
                              for i,j,h in it.combinations(range(32),3))
                print("CERTIFICATE:",hex(mask),"blue edges",len(blue),"red ranks",l,r,
                      "blue triangles",triangles,"/ 4960","class order",p,flush=True)
                assert triangles==0
        return status,c

    checked=0
    for w in [(2,2,1,1),(3,1,1,1)]:
        words=set(it.permutations([i for i,a in enumerate(w) for _ in range(a)]))
        for bits in range(64):
            red=redmask(4,[e for j,e in enumerate(it.combinations(range(4),2)) if bits>>j&1])
            opt=min(max(certify(p,red)[:2]) for p in words)
            for k in (3,4,5):
                st,_=run(w,red,k,1000)
                assert st==(2 if opt<=k else 0),(bits,w,k,opt,st)
                checked+=1
    print("rectangle pruning vs brute-force optimum:",checked,"agreements",flush=True)

    jobs=[];reds=[]
    for cid,es in enumerate(cores):
        rows=catalogue(es)
        assert len(rows)==[1,243,1074,302][cid]
        reds.append(redmask(len(next(iter(rows))),es))
        jobs.extend((sum(w[i]*w[j] for i,j in es),cid,w) for w in rows)
    jobs.sort()
    print("catalogue rebuilt:",len(jobs),"profiles;",sum(e==190 for e,_,_ in jobs),
          "have zero slack",flush=True)

    begin=time.monotonic();excluded=set();attempted=set();counts=Counter();hit=False
    def sweep(batch,ms,stop):
        global hit
        total=np.zeros(5,dtype=np.int64);out=Counter()
        for job in batch:
            if time.monotonic()-begin>=stop or hit:break
            if job in excluded:continue
            e,cid,w=job
            st,c=run(w,reds[cid],13,ms)
            total+=c;out[st]+=1;attempted.add(job)
            if st==0:
                excluded.add(job);counts[e,cid]+=1
            if st==2:
                print("parent",cid,w,e,flush=True);hit=True
        print("pass",ms,"ms/profile; statuses 0=exhausted,1=incomplete,2=witness",dict(out),
              "nodes/local rejects/rectangle rejects/clique rejects/full words",total.tolist(),
              "elapsed",round(time.monotonic()-begin,1),flush=True)

    zero=[j for j in jobs if j[0]==190]
    others=[j for j in jobs if j[0]>190]
    sweep(zero,160,65)
    sweep(zero,750,95)
    sweep(others,85,200)
    sweep([j for j in jobs if j not in attempted],140,232)
    sweep(jobs,1200,251)
    proc.stdin.close();assert proc.wait()==0
    print("certified exclusions by (blue edge count, core):",sorted(counts.items()))
    print("TOTAL exhausted",len(excluded),"attempted",len(attempted),"of",len(jobs),
          "zero-slack exhausted",sum(j[0]==190 for j in excluded),"/",len(zero),"hit",hit)
    print("SHA256 of sorted exhausted (blue edges, core, weights) repr lines:",
          hashlib.sha256("".join(repr(j)+"\n" for j in sorted(excluded)).encode()).hexdigest())
```
