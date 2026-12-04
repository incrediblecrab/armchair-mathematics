```python
# Rebuild the missing catalogue at orders 8 and 16. A tight graph is
# nonbipartite, so it has an induced shortest odd cycle. Label that cycle
# first, then label new vertices in order of discovery. For every independent
# S of already processed vertices, tightness and HT06 on G-N[S] require
# 3|N[S]| >= 8|S|. This prune does not assume the fractional conjecture.
from pathlib import Path
from tempfile import TemporaryDirectory
from shutil import which
from subprocess import run
from collections import Counter
import networkx as nx

src = r"""
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <vector>
using namespace std;
using Row = array<int,16>;
int n,g,adj[16],st[65536],pc[65536];
map<vector<int>,vector<Row>> reps;

void edge(int i,int j){ adj[i]^=1<<j; adj[j]^=1<<i; }

bool iso(const Row& h,int i,int used,int* p){
    if(i==n) return true;
    int want=0;
    for(int j=0;j<i;j++) if(adj[i]>>j&1) want|=1<<p[j];
    for(int v=0;v<n;v++) if(!(used>>v&1) && pc[h[v]]==pc[adj[i]]
                               && (h[v]&used)==want) {
        p[i]=v;
        if(iso(h,i+1,used|(1<<v),p)) return true;
    }
    return false;
}
void record(){
    vector<int> key;
    for(int i=0;i<n;i++){
        int seen=0, layer=1<<i, sig=0;
        while(layer){
            seen|=layer;
            int next=0, deg2=0;
            for(int t=layer;t;t&=t-1){
                int v=__builtin_ctz(t);
                next|=adj[v]; deg2+=(pc[adj[v]]==2);
            }
            // Unsigned arithmetic makes wraparound well-defined. Hash
            // collisions only increase exact isomorphism checks.
            sig=(int)((unsigned)sig*521u+pc[layer]*17+deg2);
            layer=next&~seen;
        }
        key.push_back(sig);
    }
    sort(key.begin(),key.end());
    auto& bucket=reps[key];
    int p[16];
    for(const Row& h:bucket) if(iso(h,0,0,p)) return;
    Row h{}; copy(adj,adj+n,h.begin()); bucket.push_back(h);
    printf("%d",n); for(int i=0;i<n;i++) printf(" %x",adj[i]); puts("");
}
bool canonical_cycle(){
    vector<int> best;
    for(int s=0;s<g;s++) for(int dir:{1,-1}){
        int id[16]={}, next=0; vector<int> a;
        for(int j=0;j<g;j++){
            int v=(s+g*j+dir*j)%g;
            int out=adj[v]&~((1<<g)-1);
            if(!out) a.push_back(0);
            else{
                int u=__builtin_ctz(out);
                if(!id[u]) id[u]=++next;
                a.push_back(id[u]);
            }
        }
        if(best.empty()) best=a;
        else if(a<best) return false;
    }
    return true;
}
void row(int i,int d,int L);
void extensions(int i,int d,int L,int start,int room){
    // Edges to undiscovered vertices form a consecutive block of fresh labels.
    for(int r=0;r<=min(room,n-d);r++){
        if(r) edge(i,d+r-1);
        if(pc[adj[i]]<2 || (i+1==d+r && d+r<n)) continue;
        if(i+1==g && !canonical_cycle()) continue;
        int R=L, closed=adj[i]|(1<<i);
        bool ok=true;
        for(int j=0;j<L;j++){
            int z=st[j];
            if(!(z>>i&1)){
                int w=(z|closed)+(1<<16);
                if(3*pc[w&65535]<8*(w>>16)){ok=false;break;}
                st[R++]=w;
            }
        }
        if(ok) row(i+1,d+r,R);
    }
    for(int r=1;r<=min(room,n-d);r++) edge(i,d+r-1);
    if(room) for(int j=start;j<d;j++){
        if((i<g && j<g) || (adj[i]>>j&1) || pc[adj[j]]==3 || (adj[i]&adj[j])) continue;
        edge(i,j); extensions(i,d,L,j+1,room-1); edge(i,j);
    }
}
void row(int i,int d,int L){
    if(i==n){record();return;}
    extensions(i,d,L,i+1,3-pc[adj[i]]);
}
int main(int argc,char**argv){
    n=atoi(argv[1]);
    for(int i=1;i<65536;i++) pc[i]=pc[i&(i-1)]+1;
    for(g=5;g<=n;g+=2){
        fill(adj,adj+n,0);
        for(int i=0;i<g;i++) edge(i,(i+1)%g);
        row(0,g,1);
    }
}
"""
from fractions import Fraction
from functools import cache
from math import lcm
import numpy as np
import sympy as sp
from scipy.optimize import linprog

def check(G):
    n=len(G)
    assert nx.is_connected(G) and not any(nx.triangles(G).values())
    assert 2 <= min(dict(G.degree()).values()) <= max(dict(G.degree()).values()) <= 3
    planar, emb=nx.check_planarity(G)
    if not planar:
        return None
    emb.check_structure()
    sets=list(nx.find_cliques(nx.complement(G)))
    k=max(map(len,sets))
    assert 8*k==3*n
    M=sorted(sum(1<<v for v in S) for S in sets if len(S)==k)
    A=np.array([[1]*len(M)]+[[(s>>v)&1 for s in M] for v in range(n)],dtype=int)
    b=[8]+[3]*n
    res=linprog(np.zeros(len(M)), A_eq=A,b_eq=b,bounds=(0,None),method="highs-ds")
    if res.success:
        J=np.flatnonzero(res.x>1e-10)
        B=sp.Matrix(A[:,J].tolist())
        x,free=B.gauss_jordan_solve(sp.Matrix(b))
        assert not free.rows and B*x==sp.Matrix(b) and all(t>=0 for t in x)
        D=lcm(*(int((t/8).q) for t in x))
        cert=[(M[int(j)],int(D*t/8)) for j,t in zip(J,x) if t]
        assert sum(a for s,a in cert)==D
        assert all(8*sum(a for s,a in cert if s>>v&1)==3*D for v in G)
        return len(M),D,cert
    assert res.status==2,res.message
    sep=linprog([-3]*n+[8],A_ub=np.c_[A[1:].T,-np.ones(len(M))],
                b_ub=np.zeros(len(M)),bounds=[(0,1)]*n+[(None,None)],method="highs-ds")
    assert sep.success
    for bits in range(3,53):
        r=[Fraction(float(x)).limit_denominator(1<<bits) for x in sep.x[:n]]
        d=lcm(*(x.denominator for x in r))
        a=[int(d*x) for x in r]
        a=[x-min(a) for x in a]
        if 8*max(sum(a[v] for v in G if s>>v&1) for s in M)<3*sum(a):
            break
    else:
        raise ArithmeticError("no verified separator")
    w=[x+1+sum(a) for x in a]
    closed=[(1<<v)|sum(1<<u for u in G[v]) for v in G]
    @cache
    def mwis(s):
        if not s: return 0
        bit=s&-s; v=bit.bit_length()-1
        return max(mwis(s^bit),w[v]+mwis(s&~closed[v]))
    W=mwis((1<<n)-1)
    assert 8*W<3*sum(w)
    return "OUTSIDE",dict(edges=sorted(G.edges()),alpha=k,a=a,w=w,W=W,lhs=8*W,rhs=3*sum(w))

compiler=which("c++") or which("g++") or which("clang++")
print("compiler",compiler,flush=True)
if compiler:
    with TemporaryDirectory() as tmp:
        exe=Path(tmp)/"enum"
        run([compiler,"-std=c++17","-O3","-x","c++","-","-o",str(exe)],
            input=src,text=True,check=True)
        for n in (8,16):
            rows=run([str(exe),str(n)],capture_output=True,text=True,check=True).stdout.splitlines()
            print("n",n,"nonisomorphic before planarity",len(rows),flush=True)
            hist=Counter()
            for line in rows:
                sz,*adj=line.split()
                G=nx.empty_graph(n)
                for i,z in enumerate(adj):
                    G.add_edges_from((i,j) for j in range(i+1,n) if int(z,16)>>j&1)
                result=check(G)
                if result is None: continue
                print("graph6",nx.to_graph6_bytes(G,header=False).strip().decode(),"result",result,flush=True)
                if result[0]=="OUTSIDE": break
                hist[G.number_of_edges()]+=1
            print("feasible classes by edge count",dict(sorted(hist.items())),flush=True)
```
