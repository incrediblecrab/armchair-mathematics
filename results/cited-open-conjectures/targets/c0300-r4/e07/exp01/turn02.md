```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"

import subprocess, tempfile, shutil
from pathlib import Path
from time import monotonic
from fractions import Fraction as F
from collections import Counter
from math import gcd, lcm

import networkx as nx
import numpy as np
from scipy.optimize import linprog

start = monotonic()

# Generate simple spherical triangulations up to 15 vertices, the last level
# having minimum degree 4. Their duals are precisely the reduced cubic cases.
src = r'''
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
#include <array>
using namespace std;
struct T {
    unsigned m[15]{};
    unsigned char r[2][15][15]{};
    void arc(int a,int b,int c){
        m[a]|=1u<<b; r[0][a][b]=c; r[1][a][c]=b;
    }
    void face(int a,int b,int c){arc(a,b,c);arc(b,c,a);arc(c,a,b);}
    void cut(int a,int b){m[a]&=~(1u<<b);m[b]&=~(1u<<a);}
};
int pop(unsigned x){return __builtin_popcount(x);}
int lo(unsigned x){return __builtin_ctz(x);}
string key(const T& t,int n){
    int deg[15], high=-1;
    for(int i=0;i<n;i++) deg[i]=pop(t.m[i]);
    struct Root{int a,b,s;}; Root roots[180]; int nr=0;
    for(int a=0;a<n;a++)for(unsigned q=t.m[a];q;q&=q-1){
        int b=lo(q);
        for(int s=0;s<2;s++){
            int h=((deg[a]*16+deg[b])*16+deg[t.r[s][a][b]])*16+
                    deg[t.r[1-s][a][b]];
            if(h>high){high=h;nr=0;}
            if(h==high)roots[nr++]={a,b,s};
        }
    }
    string best;
    for(int h=0;h<nr;h++){
        auto [a,b,s]=roots[h];
        int order[15],anchor[15],id[15]; fill(id,id+n,-1);
        id[a]=0;order[0]=a;anchor[0]=b;int used=1,pos=0;
        char code[110];
        for(int i=0;i<n;i++){
            int v=order[i],x=anchor[i];
            code[pos++]=deg[v];
            do{
                if(id[x]<0){id[x]=used;order[used]=x;anchor[used++]=v;}
                code[pos++]=id[x]; x=t.r[s][v][x];
            }while(x!=anchor[i]);
        }
        if(best.empty() || memcmp(code,best.data(),pos)<0)best.assign(code,pos);
    }
    return best;
}
T decode(const string& s,int n){
    T t;int k=0;
    for(int v=0;v<n;v++){
        int d=s[k++];
        for(int i=0;i<d;i++)t.arc(v,s[k+i],s[k+(i+1)%d]);
        k+=d;
    }
    return t;
}
int main(){
    T tet;tet.face(0,1,2);tet.face(0,2,3);tet.face(0,3,1);tet.face(1,3,2);
    vector<string> level={key(tet,4)};
    const int known[]={0,0,0,0,1,1,2,5,14,50,233,1249,7595,49566};
    for(int n=4;n<15;n++){
        unordered_set<string> next;
        for(auto& k:level){
            T t=decode(k,n);
            unsigned d3=0,d4=0;
            for(int i=0;i<n;i++){
                if(pop(t.m[i])==3)d3|=1u<<i;
                if(pop(t.m[i])==4)d4|=1u<<i;
            }
            // Inverses to deleting a minimum-degree vertex and triangulating
            // its hole by a fan. For degree 4 or 5, exterior chords are
            // noncrossing, so some fan apex is incident to no exterior chord.
            for(int a=0;a<n;a++)for(unsigned z=t.m[a];z;z&=z-1){
                int b=lo(z),c=t.r[0][a][b],d=t.r[0][a][c];
                unsigned abc=(1u<<a)|(1u<<b)|(1u<<c);
                if(n<14 && a<b && a<c && (n<13 || pop(d3&~abc)+1<=2)){
                    T h=t;h.face(a,b,n);h.face(b,c,n);h.face(c,a,n);
                    next.insert(key(h,n+1));
                }
                if(a<c && !(d3&~((1u<<b)|(1u<<d)))){
                    T h=t;h.cut(a,c);
                    h.face(a,b,n);h.face(b,c,n);h.face(c,d,n);h.face(d,a,n);
                    next.insert(key(h,n+1));
                }
                int e=t.r[0][a][d];
                if(!d3 && pop(t.m[a])>=6 && !(d4&~((1u<<b)|(1u<<e)))){
                    T h=t;h.cut(a,c);h.cut(a,d);
                    h.face(a,b,n);h.face(b,c,n);h.face(c,d,n);
                    h.face(d,e,n);h.face(e,a,n);
                    next.insert(key(h,n+1));
                }
            }
        }
        level.assign(next.begin(),next.end());
        if(n+1<=13 && int(level.size())!=known[n+1])return 10+n;
        cerr<<"triangulations "<<n+1<<": "<<level.size()<<"\n";
    }
    // A degree-4/5 deletion from the final level can create at most two
    // degree-3 vertices; hence the penultimate-level pruning is exhaustive.
    sort(level.begin(),level.end());
    for(const auto& k:level){
        T t=decode(k,15);vector<array<int,3>> faces;
        for(int a=0;a<15;a++)for(unsigned z=t.m[a];z;z&=z-1){
            int b=lo(z),c=t.r[0][a][b];
            if(a<b && a<c)faces.push_back({a,min(b,c),max(b,c)});
        }
        sort(faces.begin(),faces.end()); if(faces.size()!=26)return 40;
        int owner[15][15];memset(owner,-1,sizeof(owner));
        unsigned char adj[26][3];int sz[26]{};
        for(int i=0;i<26;i++)for(int j=0;j<3;j++){
            int a=faces[i][j],b=faces[i][(j+1)%3];if(a>b)swap(a,b);
            int f=owner[a][b];
            if(f<0)owner[a][b]=i;
            else{adj[i][sz[i]++]=f;adj[f][sz[f]++]=i;}
        }
        for(int i=0;i<26;i++){if(sz[i]!=3)return 41;sort(adj[i],adj[i]+3);}
        fwrite(adj,1,78,stdout);
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    p = Path(td)
    (p/"gen.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++")
    assert cc, "no C++ compiler"
    subprocess.run([cc,"-std=c++17","-O3",str(p/"gen.cpp"),"-o",str(p/"gen")],
                   check=True, timeout=40)
    run = subprocess.run([str(p/"gen")], capture_output=True, timeout=225)
    print(run.stderr.decode(), end="", flush=True)
    run.check_returncode()
    data = run.stdout
assert len(data) % 78 == 0
N = len(data)//78
print("cubic graphs generated:", N, "seconds:", round(monotonic()-start,1), flush=True)

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def get(i):
    raw = data[78*i:78*(i+1)]
    nb = [tuple(raw[k:k+3]) for k in range(0,78,3)]
    adj = [sum(1<<j for j in row) for row in nb]
    assert all(len(set(row)) == 3 and all(i in nb[j] and not adj[i]&adj[j]
               for j in row) for i,row in enumerate(nb))
    return nb, adj

def choose(nb, adj):
    # Maximum number of pentagons containing the edge, then smallest labels.
    best = -1
    for u in range(26):
        for v in nb[u]:
            if v <= u: continue
            count, cyc = 0, None
            for a in nb[u]:
                if a == v: continue
                for b in nb[v]:
                    if b == u: continue
                    mid = adj[a] & adj[b]
                    if mid:
                        count += mid.bit_count()
                        cyc = (u,v,b,(mid & -mid).bit_length()-1,a)
            if count > best:
                best, out = count, (u,v,cyc)
    return out

allow = [((s<<1)|(s>>4)|(s>>1)|((s&1)<<4)) & 31 for s in range(32)]
def map5(nb, cyc):
    dom = [31]*26
    for col,v in enumerate(cyc): dom[v] = 1<<col
    def solve(d, q):
        while q:
            v = q.pop()
            allowed = allow[d[v]]
            for j in nb[v]:
                e = d[j] & allowed
                if not e: return None
                if e != d[j]:
                    d[j] = e
                    q.append(j)
        v = min((i for i in range(26) if d[i] & (d[i]-1)),
                key=lambda i:d[i].bit_count(), default=None)
        if v is None: return [x.bit_length()-1 for x in d]
        for col in bits(d[v]):
            e = d.copy(); e[v] = 1<<col
            res = solve(e,[v])
            if res is not None: return res
        return None
    return solve(dom,list(cyc))

def bip(nb):
    c = [-1]*26; c[0] = 0; q = [0]
    while q:
        i = q.pop()
        for j in nb[i]:
            if c[j] == c[i]: return None
            if c[j] == -1:
                c[j] = 1-c[i]; q.append(j)
    return c

def weights(x):
    vals = [F(float(z)).limit_denominator(10**7) for z in x]
    den = lcm(*(v.denominator for v in vals))
    w = [int(v*den) for v in vals]
    g = gcd(*w)
    assert min(w)>=0 and g>0
    return [v//g for v in w]

def LP(nb, adj, u, v):
    closed = [adj[i] | 1<<i for i in range(26)]
    masks = []
    def maximal(R, P, X):
        if not P|X:
            masks.append(R); return
        pivot = ((P|X)&-(P|X)).bit_length()-1
        C = P & closed[pivot]
        while C:
            b = C & -C; j = b.bit_length()-1; C ^= b
            maximal(R|b, P & ~closed[j], X & ~closed[j])
            P ^= b; X |= b
    maximal(0,(1<<26)-1,0)
    X = ((np.asarray(masks,dtype=np.uint32)[:,None] >>
          np.arange(26,dtype=np.uint32)) & 1).astype(np.int8)
    k = len(masks)
    mat = np.zeros((26,k+1))
    mat[:,:k] = -X.T; mat[[u,v],k] = 1
    eq = np.ones((1,k+1)); eq[0,k] = 0
    rhs = np.full(26,-3/8); rhs[[u,v]] = 0
    obj = np.zeros(k+1); obj[k] = -1
    r = linprog(obj,A_ub=mat,b_ub=rhs,A_eq=eq,b_eq=[1],method="highs-ds")
    if r.status == 2:
        s = linprog(-np.ones(26),A_ub=X,b_ub=np.ones(k),method="highs-ds")
        assert s.success, s.message
        w = weights(s.x)
        M = max(sum(w[j] for j in bits(m)) for m in masks)
        assert 8*M < 3*sum(w)
        return None, [], (w,M)
    assert r.success, r.message
    idx = np.flatnonzero(r.x[:k]>1e-10)
    support = [(masks[j],h) for j,h in zip(idx,weights(r.x[idx])) if h]
    w = weights(-r.ineqlin.marginals)
    M = int((X @ np.asarray(w,dtype=np.int64 if sum(w)<2**62 else object)).max())
    D = w[u]+w[v]
    assert D>0
    t = F(8*M-3*(sum(w)-D),8*D)
    if t < F(3,8): assert 8*M<3*sum(w)
    return t,support,(w,M)

hist, methods, pending = Counter(), Counter(), []
best = None
def record(i, nb, adj, u, v, t, support, upper, method):
    global best
    def graph6():
        G = nx.Graph(); G.add_nodes_from(range(26))
        G.add_edges_from((a,b) for a,row in enumerate(nb) for b in row)
        return nx.to_graph6_bytes(G,header=False).strip().decode()
    if t is None or t < F(3,8):
        w,M = upper
        assert min(w)>=0 and 8*M<3*sum(w)
        print("STRICT FAILURE", graph6(), "edge",(u,v),"w",w,"M",M,
              "W",sum(w), flush=True)
        raise SystemExit
    T = sum(h for m,h in support)
    cov = [0]*26
    Nu,Nv = adj[u]^(1<<v),adj[v]^(1<<u)
    A=B=U=0
    for m,h in support:
        assert h>0
        for j in bits(m):
            assert not m & adj[j]
            cov[j] += h
        a,b = not (m & Nu), not (m & Nv)
        A+=a*h; B+=b*h; U+=(a or b)*h
    assert min(F(A,T),F(B,T),F(U,2*T)) == F(min(cov[u],cov[v]),T) == t
    assert all(8*x>=3*T for j,x in enumerate(cov) if j not in (u,v))
    hist[t]+=1; methods[method]+=1
    rank = (t,len(support),T)
    if best is None or rank < best[0]:
        best = (rank,graph6(),(u,v),[(hex(m),h) for m,h in support],
                (str(F(A,T)),str(F(B,T)),str(F(U,T))),upper)

scanned = 0
for i in range(N):
    if monotonic()-start>270: break
    nb,adj = get(i)
    u,v,cyc = choose(nb,adj)
    scanned += 1
    if cyc:
        c = map5(nb,cyc)
        if c is not None:
            # 5-cycle upper: 2t + 3*(3/8) <= 2. Pull back a matching
            # distribution with multiplicities 4,3,3,4,2 respectively.
            d = [(sum(1<<j for j in range(26) if c[j] in pair),h)
                 for pair,h in [((0,2),4),((0,3),3),((1,3),3),((1,4),4),((2,4),2)]]
            record(i,nb,adj,u,v,F(7,16),d,("pentagon",cyc),"C5")
            continue
    else:
        c = bip(nb)
        if c is not None:
            d = [(sum(1<<j for j in range(26) if c[j]==a),1) for a in (0,1)]
            record(i,nb,adj,u,v,F(1,2),d,("adjacent",u,v),"bipartite")
            continue
    pending.append((i,u,v))
print("first pass",scanned,"of",N,"pending LP",len(pending),
      "seconds",round(monotonic()-start,1),flush=True)

for i,u,v in pending:
    if monotonic()-start>280: break
    nb,adj = get(i)
    t,d,upper = LP(nb,adj,u,v)
    record(i,nb,adj,u,v,t,d,upper,"rational LP")
print("certified",sum(hist.values()),"of",N,"optimum counts",
      {str(t):hist[t] for t in sorted(hist)},"methods",dict(methods))
print("minimum example (objective/support size/T, graph6, edge, full masks and multiplicities, A/B/union, upper certificate):",best)
print("elapsed",round(monotonic()-start,1))
```
