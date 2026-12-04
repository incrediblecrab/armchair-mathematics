```python
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from time import monotonic
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from math import lcm
import base64, json, zlib
import networkx as nx
import numpy as np
import sympy as sp
from scipy.optimize import linprog

# Reconstruct the 2-connected catalogue without an external graph generator.
# Start at a shortest facial cycle. Each available vertex has one possible
# additional edge, on a specified face. If u uses this edge, trace a facial
# walk until it next hits the partial graph at v. This gives a simple ear:
# a face boundary cannot repeat u in a 2-connected plane graph. Its internal
# vertices can grow only on the opposite side. Thus no rotation choices or
# planarity guesses are needed for the new vertices.
src = r"""
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <map>
#include <array>
using namespace std;
using U=unsigned;
int n,d,g,k,adj[24]; long long nodes=0,leaves=0;
bool stopped=false;
chrono::steady_clock::time_point deadline;
using Row=array<int,24>;
map<vector<int>,vector<Row>> reps;
int pc(U x){return __builtin_popcount(x);}
int idx(U x){return __builtin_ctz(x);}
void toggle(int u,int v){adj[u]^=1u<<v;adj[v]^=1u<<u;}
bool indep(U s,int need){
    while(need>0){
        if(pc(s)<need)return false;
        int v=-1,hi=-1; U t=s;
        while(t){
            int i=idx(t);t&=t-1;
            int a=pc(adj[i]&s);
            if(a<=1){v=i;hi=a;break;}
            if(a>hi){v=i;hi=a;}
        }
        if(hi>1 && indep(s&~(1u<<v),need))return true;
        s&=~(adj[v]|(1u<<v));--need;
    }
    return true;
}
bool iso(const Row& h,int i,U used,int *p){
    if(i==n)return true;
    U want=0;
    for(int j=0;j<i;j++)if(adj[i]>>j&1)want|=1u<<p[j];
    for(int v=0;v<n;v++)if(!(used>>v&1) && pc(h[v])==pc(adj[i]) && (h[v]&used)==want){
        p[i]=v;if(iso(h,i+1,used|(1u<<v),p))return true;
    }
    return false;
}
void record(){
    vector<int> key;
    for(int i=0;i<n;i++){
        U seen=0,lay=1u<<i,sig=0;
        while(lay){
            seen|=lay; U z=0;int t2=0;
            for(U t=lay;t;t&=t-1){int v=idx(t);z|=adj[v];t2+=pc(adj[v])==2;}
            sig=sig*521u+pc(lay)*25+t2;lay=z&~seen;
        }
        key.push_back((int)sig);
    }
    sort(key.begin(),key.end());auto &bucket=reps[key];int p[24];
    for(auto &h:bucket)if(iso(h,0,0,p))return;
    Row h{};copy(adj,adj+n,h.begin());bucket.push_back(h);
    printf("G");for(int i=0;i<n;i++)printf(" %x",adj[i]);puts("");fflush(stdout);
}
struct Face{int len;int b[24];const Face *next;};
// Activated boundary vertices have labels below 32. The others cannot
// receive an edge on THIS face, even if they can on another face.
void visit(const Face *f,int used,int twos,U marked,int excess){
    if(stopped)return;
    if((++nodes&65535)==0 && chrono::steady_clock::now()>deadline){stopped=true;return;}
    if(!f){
        if(used==n && twos==d){
            ++leaves;
            if(!indep((1u<<n)-1,k+1))record();
        }
        return;
    }
    int start=-1,avail=0;
    for(int t=0;t<f->len;t++)if(f->b[t]<32){if(start<0)start=t;++avail;}
    if(!avail){
        if(f->len>=g && f->len-g<=excess)
            visit(f->next,used,twos,marked,excess-(f->len-g));
        return;
    }
    int u=f->b[start];
    // Two degree-two vertices with a common neighbor would be independent
    // with a closed neighborhood of size <=5, contradicting HT06 on its complement.
    if(twos<d && !(marked&adj[u])){
        Face z=*f;z.b[start]+=32;
        visit(&z,used,twos+1,marked|adj[u],excess);
    }
    if(avail==1)return;
    int a[24];for(int j=0;j<f->len;j++)a[j]=f->b[(start+j)%f->len];
    int later=avail-1;
    for(int j=1;j<f->len;j++){
        int v=a[j];if(v>=32)continue;--later;
        if(later==1 && twos==d)continue;
        int maxq=min(n-used,g+excess-2);
        // If B has no available vertices it is a final face.
        int blo=f->len-j+1;
        int minq=later?0:max(0,g-blo);
        if(!later)maxq=min(maxq,g+excess-blo);
        for(int q=minq;q<=maxq;q++){
            if(!q && ((adj[u]>>v&1)||(adj[u]&adj[v])))continue;
            if(q==1 && (adj[u]>>v&1))continue;
            int last=u;
            for(int t=0;t<q;t++){toggle(last,used+t);last=used+t;}
            toggle(last,v);
            Face A,B;A.next=f->next;B.next=&A;
            A.len=B.len=0;
            A.b[A.len++]=u+32;
            for(int i=1;i<j;i++)A.b[A.len++]=a[i];
            A.b[A.len++]=v+32;
            for(int i=q-1;i>=0;i--)A.b[A.len++]=used+i;
            B.b[B.len++]=v+32;
            for(int i=j+1;i<f->len;i++)B.b[B.len++]=a[i];
            B.b[B.len++]=u+32;
            for(int i=0;i<q;i++)B.b[B.len++]=used+i+32;
            visit(&B,used+q,twos,marked,excess);
            last=u;
            for(int t=0;t<q;t++){toggle(last,used+t);last=used+t;}
            toggle(last,v);
            if(stopped)return;
        }
    }
}
int main(int argc,char **argv){
    n=atoi(argv[1]);d=atoi(argv[2]);g=atoi(argv[3]);k=3*n/8;
    deadline=chrono::steady_clock::now()+chrono::milliseconds(atoi(argv[4]));
    Face F;F.len=g;F.next=nullptr;
    for(int i=0;i<g;i++){F.b[i]=i;toggle(i,(i+1)%g);}
    int m=(3*n-d)/2;
    visit(&F,g,0,0,2*m-g*(2+m-n));
    printf("END %d %lld %lld\n",!stopped,nodes,leaves);
}
"""

def exact_hull(G):
    n=len(G)
    assert nx.is_biconnected(G) and not any(nx.triangles(G).values())
    assert max(dict(G.degree()).values()) <= 3
    yes,emb=nx.check_planarity(G)
    assert yes
    emb.check_structure()
    sets=list(nx.find_cliques(nx.complement(G)))
    k=max(map(len,sets))
    assert 8*k==3*n
    M=sorted(sum(1<<v for v in S) for S in sets if len(S)==k)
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
        a=[int(L*x) for x in r]
        a=[t-min(a) for t in a]
        if 8*max(sum(a[v] for v in G if s>>v&1) for s in M)<3*sum(a):break
    else: raise ArithmeticError("unverified separator")
    w=[x+1+sum(a) for x in a]
    closed=[(1<<v)|sum(1<<u for u in G[v]) for v in range(n)]
    @cache
    def mw(s):
        if not s:return 0
        b=s&-s;v=b.bit_length()-1
        return max(mw(s^b),w[v]+mw(s&~closed[v]))
    W=mw((1<<n)-1)
    assert 8*W<3*sum(w)
    print("COUNTEREXAMPLE",sorted(G.edges()),"k",k,"a",a,"w",w,"W",W,
          "8W",8*W,"3sum",3*sum(w),flush=True)
    raise SystemExit

records=[]
buckets=defaultdict(list)
end=monotonic()+253
with TemporaryDirectory() as td:
    exe=str(Path(td)/"ears")
    run(["c++","-x","c++","-std=c++17","-O3","-","-o",exe],input=src,text=True,check=True)
    for n in (8,16,24):
        for d in range(0,n//2+1,2):
            m=(3*n-d)//2
            for g in range(4,2*m//(2+m-n)+1):
                ms=int(1000*min(17,max(0,end-monotonic())))
                if ms<300:break
                tic=monotonic()
                lines=run([exe,str(n),str(d),str(g),str(ms)],capture_output=True,
                          text=True,check=True).stdout.splitlines()
                tag,done,nodes,leaves=lines[-1].split()
                assert tag=="END"
                new=0
                for line in lines[:-1]:
                    tag,*adj=line.split()
                    G=nx.empty_graph(n)
                    for i,x in enumerate(adj):
                        G.add_edges_from((i,j) for j in range(i+1,n) if int(x,16)>>j&1)
                    key=(n,d,nx.weisfeiler_lehman_graph_hash(G,iterations=6))
                    if any(nx.is_isomorphic(G,H) for H in buckets[key]):continue
                    buckets[key].append(G)
                    result=exact_hull(G)
                    code=nx.to_graph6_bytes(G,header=False).decode().strip()
                    records.append([code,*result]);new+=1
                print("n,d,minface",n,d,g,"complete",done,"nodes",nodes,"leaves",leaves,
                      "new feasible",new,"seconds",round(monotonic()-tic,2),flush=True)
print("certified classes",dict(Counter(len(nx.from_graph6_bytes(r[0].encode())) for r in records)))
print("records [graph6,#maximum,D,atoms] as zlib+base85",
      base64.b85encode(zlib.compress(json.dumps(records,separators=(",",":")).encode(),9)).decode())
```
