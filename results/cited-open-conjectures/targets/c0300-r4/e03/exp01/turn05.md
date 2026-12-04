```python
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from time import monotonic
from collections import defaultdict, Counter
from fractions import Fraction
from functools import cache
from math import lcm
import networkx as nx
import numpy as np
import sympy as sp
from scipy.optimize import linprog

# Suppress the degree-two paths before enumerating plane embeddings.
# In a tight graph two degree-two vertices cannot have a common neighbor:
# their independent pair would delete at most 5 vertices, contradicting HT06.
# Likewise no 4-cycle can contain a degree-two vertex (take its opposite pair).
# Thus suppressed edges form a matching, each subdivided once or twice, and
# the cubic kernel of a biconnected graph is simple. A twice-subdivided edge
# must lie in a kernel triangle: otherwise suppressing just its two vertices
# gives a triangle-free graph on n-2 vertices with independence number k-1.
# Conversely every kernel triangle must get a double, since one single gives
# a forbidden 4-cycle. These are necessary filters, not fractional assumptions.
src = r"""
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <vector>
using namespace std;
using U=unsigned;
using Row=array<U,24>;
int n,p,d,k,g,adj[24],ed[36][2],tr[24][3],ne,nt;
long long nodes,leaves,kernels,choices;
bool stop=false;
chrono::steady_clock::time_point deadline;
map<vector<U>,vector<Row>> seenK,seenG;
int pc(U x){return __builtin_popcount(x);}
int ix(U x){return __builtin_ctz(x);}
void edge(int x,int y){adj[x]^=1u<<y;adj[y]^=1u<<x;}
bool independent(U s,int need){
    while(need>0){
        if(pc(s)<need)return false;
        int v=-1,hi=-1;
        for(U t=s;t;t&=t-1){
            int i=ix(t),a=pc(adj[i]&s);
            if(a<=1){v=i;hi=a;break;}
            if(a>hi){v=i;hi=a;}
        }
        if(hi>1 && independent(s&~(1u<<v),need))return true;
        s&=~(adj[v]|(1u<<v));--need;
    }
    return true;
}
bool iso(const Row& h,int i,int len,U used,int *perm){
    if(i==len)return true;
    U want=0;
    for(U t=adj[i]&((1u<<i)-1);t;t&=t-1)want|=1u<<perm[ix(t)];
    U cand=((1u<<len)-1)&~used;
    if(want)cand&=h[ix(want)];
    for(;cand;cand&=cand-1){
        int v=ix(cand);
        if((h[v]&used)!=want || pc(h[v])!=pc(adj[i]))continue;
        perm[i]=v;
        if(iso(h,i+1,len,used|(1u<<v),perm))return true;
    }
    return false;
}
bool isnew(map<vector<U>,vector<Row>>& seen,int len){
    vector<U> key;
    for(int i=0;i<len;i++){
        U seen=0,layer=1u<<i,sig=0;
        while(layer){
            seen|=layer;U z=0;int deg2=0,internal=0;
            for(U t=layer;t;t&=t-1){
                int v=ix(t);z|=adj[v];deg2+=pc(adj[v])==2;
                internal+=pc(adj[v]&layer);
            }
            sig=sig*13831u+pc(layer)*611+deg2*25+internal;
            layer=z&~seen;
        }
        key.push_back(sig);
    }
    sort(key.begin(),key.end());auto &bucket=seen[key];int a[24];
    for(const Row& h:bucket)if(iso(h,0,len,0,a))return false;
    Row h{};copy(adj,adj+len,h.begin());bucket.push_back(h);return true;
}
void output(){
    if(!isnew(seenG,n))return;
    printf("G");for(int i=0;i<n;i++)printf(" %x",adj[i]);puts("");fflush(stdout);
}
void singles(int start,int used,int rem,U blocked,int h){
    if(independent((1u<<used)-1,k-h+1))return;
    if(!rem){output();return;}
    for(int e=start;e<ne;e++){
        int u=ed[e][0],v=ed[e][1];U ends=(1u<<u)|(1u<<v);
        if(blocked&ends)continue;
        edge(u,v);edge(u,used);edge(used,v);
        singles(e+1,used+1,rem-1,blocked|ends,h);
        edge(u,v);edge(u,used);edge(used,v);
    }
}
// During the singles search, the h doubles are suppressed; each restores
// exactly one unit of alpha. Materialize them only at the output boundary.
int dbl[12],nh;
void finalsingles(int start,int used,int rem,U blocked){
    if(independent((1u<<used)-1,k-nh+1))return;
    if(!rem){
        choices++;
        for(int i=0;i<nh;i++){
            int u=ed[dbl[i]][0],v=ed[dbl[i]][1],a=used+2*i;
            edge(u,v);edge(u,a);edge(a,a+1);edge(a+1,v);
        }
        output();
        for(int i=0;i<nh;i++){
            int u=ed[dbl[i]][0],v=ed[dbl[i]][1],a=used+2*i;
            edge(u,v);edge(u,a);edge(a,a+1);edge(a+1,v);
        }
        return;
    }
    for(int e=start;e<ne;e++){
        int u=ed[e][0],v=ed[e][1];U ends=(1u<<u)|(1u<<v);
        if(blocked&ends)continue;
        edge(u,v);edge(u,used);edge(used,v);
        finalsingles(e+1,used+1,rem-1,blocked|ends);
        edge(u,v);edge(u,used);edge(used,v);
    }
}
U cover[36];
void doubles(U hit,U blocked){
    if(hit==(1u<<nt)-1){finalsingles(0,p,d-2*nh,blocked);return;}
    if(2*nh+2>d)return;
    int j=ix(((1u<<nt)-1)&~hit);
    for(int z=0;z<3;z++){
        int e=tr[j][z];U ends=(1u<<ed[e][0])|(1u<<ed[e][1]);
        if(ends&blocked)continue;
        dbl[nh++]=e;doubles(hit|cover[e],blocked|ends);--nh;
    }
}
void kernel(){
    ++leaves;
    if(independent((1u<<p)-1,k-(g==3)+1))return;
    if(!isnew(seenK,p))return;
    ++kernels;
    int id[24][24];
    ne=nt=0;
    for(int u=0;u<p;u++)for(int v=u+1;v<p;v++)if(adj[u]>>v&1){
        ed[ne][0]=u;ed[ne][1]=v;id[u][v]=id[v][u]=ne;cover[ne++]=0;
    }
    for(int e=0;e<ne;e++){
        int u=ed[e][0],v=ed[e][1];
        for(U t=(adj[u]&adj[v])&~((1u<<(v+1))-1);t;t&=t-1){
            if(nt>=d)return;
            int w=ix(t);
            tr[nt][0]=e;tr[nt][1]=id[u][w];tr[nt][2]=id[v][w];
            for(int j=0;j<3;j++)cover[tr[nt][j]]|=1u<<nt;
            ++nt;
        }
    }
    if(d-min(d/2,nt)>p/2)return;
    nh=0;doubles(0,0);
}
struct Face{int len,b[24];const Face *next;};
void visit(const Face *f,int used,int excess,int tri){
    if(stop)return;
    if((++nodes&65535)==0 && chrono::steady_clock::now()>deadline){stop=true;return;}
    if(!f){if(used==p)kernel();return;}
    int s=-1,avail=0;
    for(int i=0;i<f->len;i++)if(f->b[i]<32){if(s<0)s=i;++avail;}
    if(!avail){
        if(f->len>=g && f->len-g<=excess && tri+(f->len==3)<=d)
            visit(f->next,used,excess-f->len+g,tri+(f->len==3));
        return;
    }
    if(avail==1)return;
    int a[24];for(int i=0;i<f->len;i++)a[i]=f->b[(s+i)%f->len];
    int u=a[0],later=avail-1;
    for(int j=1;j<f->len;j++){
        int v=a[j];if(v>=32)continue;
        if(--later==1)continue;
        int lb=f->len-j+1;
        int hi=min(p-used,g+excess-2),lo=0;
        if(!later){hi=min(hi,g+excess-lb);lo=max(0,g-lb);}
        for(int q=lo;q<=hi;q++){
            if(q+avail-2-later==1)continue;
            if(!q && ((adj[u]>>v&1) || (g>=4 && (adj[u]&adj[v]))))continue;
            if(q==1 && g>=4 && (adj[u]>>v&1))continue;
            int last=u;
            for(int t=0;t<q;t++){edge(last,used+t);last=used+t;}edge(last,v);
            Face A,B;A.next=f->next;A.len=0;B.next=&A;B.len=0;
            A.b[A.len++]=u+32;
            for(int t=1;t<j;t++)A.b[A.len++]=a[t];
            A.b[A.len++]=v+32;
            for(int t=q-1;t>=0;t--)A.b[A.len++]=used+t;
            if(later){
                B.b[B.len++]=v+32;
                for(int t=j+1;t<f->len;t++)B.b[B.len++]=a[t];
                B.b[B.len++]=u+32;
                for(int t=0;t<q;t++)B.b[B.len++]=used+t+32;
                visit(&B,used+q,excess,tri);
            }else if(tri+(lb+q==3)<=d)
                visit(&A,used+q,excess-lb-q+g,tri+(lb+q==3));
            last=u;
            for(int t=0;t<q;t++){edge(last,used+t);last=used+t;}edge(last,v);
            if(stop)return;
        }
    }
}
int main(int argc,char**argv){
    n=atoi(argv[1]);d=atoi(argv[2]);g=atoi(argv[3]);p=n-d;k=3*n/8;
    deadline=chrono::steady_clock::now()+chrono::milliseconds(atoi(argv[4]));
    Face F;F.len=g;F.next=nullptr;
    for(int i=0;i<g;i++){F.b[i]=i;edge(i,(i+1)%g);}
    visit(&F,g,3*p-g*(2+p/2),g==3);
    printf("END %d %lld %lld %lld %lld\n",!stop,nodes,leaves,kernels,choices);
}
"""

def hull(G):
    n=len(G)
    assert nx.is_biconnected(G) and not any(nx.triangles(G).values())
    assert max(dict(G.degree()).values())==3
    yes,emb=nx.check_planarity(G); assert yes
    emb.check_structure()
    C=list(nx.find_cliques(nx.complement(G)))
    k=max(map(len,C)); assert 8*k==3*n
    M=sorted(sum(1<<v for v in S) for S in C if len(S)==k)
    A=np.array([[1]*len(M)]+[[(s>>v)&1 for s in M] for v in range(n)],dtype=int)
    b=[8]+[3]*n
    res=linprog(np.zeros(len(M)),A_eq=A,b_eq=b,bounds=(0,None),method="highs-ds")
    if res.success:
        J=np.flatnonzero(res.x>1e-10)
        C=sp.Matrix(A[:,J].tolist())
        x,free=C.gauss_jordan_solve(sp.Matrix(b))
        assert not free.rows and C*x==sp.Matrix(b) and all(t>=0 for t in x)
        D=lcm(*(int((t/8).q) for t in x))
        atoms=[(M[int(j)],int(D*t/8)) for j,t in zip(J,x) if t]
        assert sum(a for s,a in atoms)==D
        assert all(8*sum(a for s,a in atoms if s>>v&1)==3*D for v in G)
        return len(M),D,atoms
    assert res.status==2
    sep=linprog([-3]*n+[8],A_ub=np.c_[A[1:].T,-np.ones(len(M))],b_ub=np.zeros(len(M)),
                bounds=[(0,1)]*n+[(None,None)],method="highs-ds")
    assert sep.success
    for bits in range(3,54):
        r=[Fraction(float(x)).limit_denominator(1<<bits) for x in sep.x[:n]]
        L=lcm(*(x.denominator for x in r))
        a=[int(L*x) for x in r]; a=[t-min(a) for t in a]
        if 8*max(sum(a[v] for v in G if s>>v&1) for s in M)<3*sum(a):break
    else: raise ArithmeticError("unverified separator")
    w=[x+1+sum(a) for x in a]
    closed=[(1<<v)|sum(1<<u for u in G[v]) for v in range(n)]
    @cache
    def mw(s):
        if not s:return 0
        b=s&-s;v=b.bit_length()-1
        return max(mw(s^b),w[v]+mw(s&~closed[v]))
    W=mw((1<<n)-1);assert 8*W<3*sum(w)
    print("COUNTEREXAMPLE edges",sorted(G.edges()),"alpha",k,"a",a,"w",w,
          "W",W,"8W",8*W,"3sum",3*sum(w),flush=True)
    raise SystemExit

records={}
buckets=defaultdict(list)
end=monotonic()+254
with TemporaryDirectory() as td:
    exe=str(Path(td)/"kernels")
    run(["c++","-x","c++","-std=c++17","-O3","-","-o",exe],input=src,text=True,check=True)
    for n in (8,16,24):
        for d in range(0,n//2+1,2):
            p=n-d
            for g in range(3 if d>=2 else 4,(3*p)//(2+p//2)+1):
                ms=int(1000*min(58,max(0,end-monotonic())))
                if ms<300:break
                tic=monotonic()
                lines=run([exe,str(n),str(d),str(g),str(ms)],capture_output=True,
                          text=True,check=True).stdout.splitlines()
                tag,done,nodes,leaves,kernels,choices=lines[-1].split()
                assert tag=="END"
                new=0
                for line in lines[:-1]:
                    tag,*adj=line.split()
                    G=nx.empty_graph(n)
                    for i,x in enumerate(adj):
                        G.add_edges_from((i,j) for j in range(i+1,n) if int(x,16)>>j&1)
                    if any(nx.is_isomorphic(G,H) for H in buckets[n,d]):continue
                    buckets[n,d].append(G)
                    result=hull(G)
                    code=nx.to_graph6_bytes(G,header=False).decode().strip()
                    records[code]=result;new+=1
                    print("CERT",code,"m",result[0],"D",result[1],"atoms",len(result[2]),flush=True)
                print("n,d,g",n,d,g,"complete",done,"nodes",nodes,"leaves",leaves,
                      "eligible kernels",kernels,"tight choices",choices,"new",new,
                      "seconds",round(monotonic()-tic,2),flush=True)
print("distinct certified biconnected classes by (n,degree-two count):",
      {t:len(gs) for t,gs in sorted(buckets.items())})
```
