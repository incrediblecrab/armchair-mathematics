```python
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
from pathlib import Path
from tempfile import TemporaryDirectory
import base64, shutil, subprocess, zlib
import networkx as nx

def edge(u,v):
    return min(u,v),max(u,v)

def canonical(E, autos=False):
    n=1+max(max(e) for e in E)
    M=[[0]*n for _ in range(n)]
    for u,v in E:
        M[u][v]+=1
        if u!=v: M[v][u]+=1
    best,orders=None,[]
    def visit(P):
        nonlocal best,orders
        while True:
            Q=[]
            for B in P:
                if len(B)==1:
                    Q.append(B)
                    continue
                groups={}
                for u in B:
                    s=(M[u][u],*(sum(M[u][v] for v in A) for A in P))
                    groups.setdefault(s,[]).append(u)
                Q.extend(groups[k] for k in sorted(groups))
            if len(Q)==len(P): break
            P=Q
        split=[(len(b),i) for i,b in enumerate(P) if len(b)>1]
        if split:
            _,i=min(split)
            for u in P[i]:
                visit(P[:i]+[[u],[v for v in P[i] if v!=u]]+P[i+1:])
        else:
            p=tuple(b[0] for b in P)
            k=bytes(M[u][v] for i,u in enumerate(p) for v in p[i:])
            if best is None or k<best: best,orders=k,[p]
            elif autos and k==best: orders.append(p)
    visit([list(range(n))])
    return best,orders

def grow(cores):
    out={}
    for E in cores:
        n=1+max(max(e) for e in E)
        def put(drop,add):
            F=tuple(sorted([e for k,e in enumerate(E) if k not in drop]+[edge(*e) for e in add]))
            out.setdefault(canonical(F)[0],F)
        for i,(a,b) in enumerate(E):
            put((i,),[(a,n),(n,n+1),(n,n+1),(n+1,b)])
            put((i,),[(a,n),(n,b),(n,n+1),(n+1,n+1)])
            for j,(c,d) in enumerate(E[:i]):
                put((i,j),[(a,n),(b,n),(c,n+1),(d,n+1),(n,n+1)])
    return [out[k] for k in sorted(out)]

def subdivisions(E):
    n=1+max(max(e) for e in E)
    groups=sorted(set(E)); mult=Counter(E)
    _,O=canonical(E,True)
    move=set()
    for q in O:
        f=dict(zip(O[0],q))
        move.add(tuple(groups.index(edge(f[a],f[b])) for a,b in groups))
    opts=[[t for t in combinations_with_replacement(range(6),mult[a,b])
           if sum(t)<=5 and (a!=b or min(t)>=2) and t.count(0)<=1] for a,b in groups]
    seen=set()
    def visit(i,left,key):
        if i<len(groups):
            for t in opts[i]:
                if sum(t)<=left: yield from visit(i+1,left-sum(t),key+(t,))
        elif left==0 and key not in seen:
            seen.update(tuple(key[j] for j in p) for p in move)
            v=n; F=[]
            for (a,b),lengths in zip(groups,key):
                for l in lengths:
                    path=(a,*range(v,v+l),b); v+=l
                    F.extend(edge(x,y) for x,y in zip(path,path[1:]))
            yield tuple(sorted(F))
    yield from visit(0,5,())

pieces=[(5,tuple(sorted(edge(i,(i+1)%5) for i in range(5))))]
cores=[((0,1),)*3,((0,0),(0,1),(1,1))]
for n in (2,4,6,8):
    if n>2: cores=grow(cores)
    pieces.extend((n+5,F) for E in cores for F in subdivisions(E))
sizes=Counter(n for n,_ in pieces)
assert sizes=={5:1,7:6,9:52,11:536,13:6374}

# Recompute the exact list, not just its cardinality, of layouts without
# a colouring avoiding D on the ten ports.
cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using W=uint64_t;
const int K=100000,T[]={1,10,100,1000,10000},R[]={1,1,2,3};
int stamp[K],score[K],orb[K],cnt[K],avg[K];vector<int> tr;
bool ok(int a,int b){
    return a/4!=b/4 && ((a|b)&1) && (a/4!=2||(b&2)) && (b/4!=2||(a&2));
}
struct Graph{
    int n,m,d[16][16],deg[16]{},port[5],idx[16],order[16],col[16]{};
    unsigned ban[16][4]{},near1[16]{},chosen[4]{};
    vector<int> states;
    void read(){
        cin>>n>>m;
        for(int i=0;i<n;++i)for(int j=0;j<n;++j)d[i][j]=i==j?0:100;
        for(int i=0;i<m;++i){
            int a,b;cin>>a>>b;assert(a!=b&&d[a][b]==100);
            d[a][b]=d[b][a]=1;++deg[a];++deg[b];
        }
        int k=0;
        for(int i=0;i<n;++i){
            idx[i]=-1;
            if(deg[i]==2){assert(k<5);port[k]=i;idx[i]=k++;}
            else assert(deg[i]==3);
        }
        assert(k==5);
        for(int h=0;h<n;++h)for(int i=0;i<n;++i)for(int j=0;j<n;++j)
            d[i][j]=min(d[i][j],d[i][h]+d[h][j]);
        for(int i=0;i<n;++i){
            for(int j=0;j<n;++j){
                assert(d[i][j]<100);
                for(int c=0;c<4;++c)if(d[i][j]<=R[c])ban[i][c]|=1u<<j;
            }
            for(int j=0;j<5;++j)if(d[i][port[j]]<=1)near1[i]|=1u<<j;
        }
        unsigned used=0;
        for(int i=0;i<n;++i){
            int best=-1,score=-1;
            for(int j=0;j<n;++j)if(!(used>>j&1)){
                int s=10*__builtin_popcount(used&ban[j][0])+deg[j];
                if(s>score)score=s,best=j;
            }
            order[i]=best;used|=1u<<best;
        }
    }
    void dfs(int i,unsigned C,unsigned D,int id){
        if(i==n){
            int s=0;
            for(int j=0;j<5;++j){
                int c=col[port[j]],digit=4*c+((D>>j)&1);
                if(c!=2)digit+=2*((C>>j)&1);
                s+=T[j]*digit;
            }
            if(stamp[s]!=id){stamp[s]=id;states.push_back(s);}
            return;
        }
        int v=order[i];
        for(int c=0;c<(idx[v]<0?4:3);++c)if(!(ban[v][c]&chosen[c])){
            col[v]=c;chosen[c]|=1u<<v;
            dfs(i+1,c==2?C&~near1[v]:C,c==3?D&~near1[v]:D,id);
            chosen[c]^=1u<<v;
        }
    }
};
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int N;cin>>N;int L=(N+63)/64;
    vector<vector<int>> left(N);vector<int> sz(N);
    vector<W> a(size_t(K)*L),b(a.size());
    for(int id=0;id<N;++id){
        Graph g;g.read();g.dfs(0,31,31,id+1);sz[id]=g.n;
        for(int s:g.states){
            a[size_t(s)*L+id/64]|=W(1)<<(id%64);
            int v=s;while(v && v%10>=8)v/=10;
            if(v%10<4)left[id].push_back(s);
        }
    }
    for(int stride:T){
        for(int base=0;base<K;base+=10*stride)for(int t=0;t<stride;++t)
            for(int x=0;x<10;++x){
                W*out=&b[size_t(base+t+x*stride)*L];fill(out,out+L,0);
                for(int y=0;y<10;++y)if(ok(x,y)){
                    const W*in=&a[size_t(base+t+y*stride)*L];
                    for(int h=0;h<L;++h)out[h]|=in[h];
                }
            }
        a.swap(b);
    }
    vector<W>().swap(b);
    vector<array<int,5>> perms;array<int,5> p{0,1,2,3,4};
    do{perms.push_back(p);}while(next_permutation(p.begin(),p.end()));
    tr.resize(120*K);
    for(int s=0;s<K;++s){
        array<int,5>d;
        for(int i=0;i<5;++i)d[i]=s/T[i]%10;
        for(int k=0;k<120;++k){
            int q=0;for(int i=0;i<5;++i)q+=d[i]*T[perms[k][i]];
            tr[k*K+s]=q;
        }
        sort(d.begin(),d.end());int q=0;for(int i=0;i<5;++i)q+=d[i]*T[i];
        orb[s]=q;++cnt[q];
        for(int h=0;h<L;++h)score[s]+=__builtin_popcountll(a[size_t(s)*L+h]);
        avg[q]+=score[s];
    }
    for(int s=0;s<K;++s)if(cnt[s])avg[s]=100LL*avg[s]/cnt[s];
    vector<W> rem(L);vector<int> active(L);
    for(int id=0;id<N;++id){
        int start=lower_bound(sz.begin(),sz.end(),sz[id])-sz.begin();
        auto &ss=left[id];
        sort(ss.begin(),ss.end(),[](int u,int v){
            return avg[orb[u]]!=avg[orb[v]]?avg[orb[u]]>avg[orb[v]]:u<v;
        });
        for(int k=0;k<120;++k){
            int A=0;
            for(int h=start/64;h<L;++h){rem[h]=~W(0);active[A++]=h;}
            rem[start/64]&=~W(0)<<(start%64);
            if(N%64)rem[L-1]&=(W(1)<<(N%64))-1;
            for(int s:ss){
                const W*row=&a[size_t(tr[k*K+s])*L];
                int j=0;
                for(int i=0;i<A;++i){
                    int h=active[i];if(rem[h]&=~row[h])active[j++]=h;
                }
                A=j;if(!A)break;
            }
            for(int i=0;i<A;++i){
                int h=active[i];
                for(W v=rem[h];v;v&=v-1)
                    cout<<id<<" "<<64*h+__builtin_ctzll(v)<<" "<<k<<"\n";
            }
        }
    }
}
'''
with TemporaryDirectory() as td:
    path=Path(td)
    (path/"run.cpp").write_text(cpp)
    cc=shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3","-march=native",str(path/"run.cpp"),"-o",str(path/"run")],check=True)
    data=[str(len(pieces))]+[" ".join(map(str,[n,len(E),*(v for e in E for v in e)])) for n,E in pieces]
    run=subprocess.run([str(path/"run")],input="\n".join(data),text=True,stdout=subprocess.PIPE,check=True)
hard=[tuple(map(int,line.split())) for line in run.stdout.splitlines()]
print("Layouts needing unrestricted checks:",len(hard),flush=True)

from pysat.solvers import Glucose4
R=(1,1,2,3)
P=list(permutations(range(5)))
def var(v,c):
    return 4*v+c+1
def ports(E):
    return sorted(v for v,d in Counter(x for e in E for x in e).items() if d==2)
def whole(i,j,k):
    n,E=pieces[i];m,F=pieces[j]
    U,V=ports(E),[n+x for x in ports(F)]
    g=nx.Graph()
    g.add_nodes_from(range(n+m))
    g.add_edges_from(E)
    g.add_edges_from((n+x,n+y) for x,y in F)
    g.add_edges_from((U[a],V[b]) for a,b in enumerate(P[k]))
    assert len(g)==n+m and g.number_of_edges()==3*(n+m)//2 and nx.is_connected(g)
    assert all(d==3 for _,d in g.degree()) and nx.number_of_selfloops(g)==0
    return g,U+V
def cnf(g):
    ds=dict(nx.all_pairs_shortest_path_length(g))
    clauses=[]
    for v in range(len(g)):
        vs=[var(v,c) for c in range(4)]
        clauses.append(vs)
        clauses.extend([-a,-b] for a,b in combinations(vs,2))
    for u,v in combinations(range(len(g)),2):
        for c,r in enumerate(R):
            if ds[u][v]<=r:
                clauses.append([-var(u,c),-var(v,c)])
    return ds,clauses

hist=Counter()
representatives={}
for i,j,k in hard:
    n,m=pieces[i][0],pieces[j][0]
    g,T=whole(i,j,k)
    ds,clauses=cnf(g)
    with Glucose4(bootstrap_with=clauses) as s:
        assert not s.solve(assumptions=[-var(v,3) for v in T]), (i,j,k)
        if not s.solve():
            if len(g)!=10 or not nx.is_isomorphic(g,nx.petersen_graph()):
                with Glucose4(bootstrap_with=clauses,with_proof=True) as proof:
                    assert not proof.solve()
                    drup="\n".join(proof.get_proof())+"\n"
                print("NON-PETERSEN UNSAT",i,j,P[k],"order",len(g),"edges",sorted(g.edges()))
                print("DRUP for cnf(g) above, zlib+base85:",base64.b85encode(zlib.compress(drup.encode(),9)).decode())
                raise SystemExit
            hist[n,m,"Petersen"]+=1
            continue
        def model():
            pos={v for v in s.get_model() if v>0}
            return tuple(next(c for c in range(4) if var(v,c) in pos) for v in range(len(g)))
        x=model()
        upper=sum(x[v]==3 for v in T)
        assert upper>=1
        for num in range(1,upper):
            for allowed in combinations(T,num):
                if s.solve(assumptions=[-var(v,3) for v in T if v not in allowed]):
                    x=model()
                    break
            else:
                continue
            break
        dports=sum(x[v]==3 for v in T)
        assert all(x[u]!=x[v] or ds[u][v]>R[x[u]] for u,v in combinations(range(len(g)),2))
        hist[n,m,dports]+=1
        tag=(bool(n==5),dports)
        if tag not in representatives:
            representatives[tag]=(n,m,sorted(g.edges()),T,"".join("ABCD"[c] for c in x))
print("Full-distance results on all residuals (left order, right order, minimum D ports or Petersen):")
for key,val in sorted(hist.items(),key=lambda z:(z[0][0],z[0][1],str(z[0][2]))):
    print(key,val)
total=sum(120*sizes[n]*sizes[m] for n in sizes for m in sizes if n<=m)
print("All layouts:",total,"no D port needed:",total-len(hard),
      "at least one D port needed but SAT:",sum(v for (n,m,c),v in hist.items() if c!="Petersen"),
      "UNSAT:",sum(v for (n,m,c),v in hist.items() if c=="Petersen"))
for tag,item in representatives.items():
    print("example (bare side?, minimum D ports)",tag,"(n,m,edges,ports,witness)",item)
```
