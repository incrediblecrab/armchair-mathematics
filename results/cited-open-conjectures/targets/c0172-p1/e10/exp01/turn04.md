```python
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
from itertools import combinations, product
from functools import cache, reduce
from operator import and_, or_
import ctypes as ct
import subprocess
import time
import numpy as np
import networkx as nx

cpp = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <vector>
#include <unordered_set>
using namespace std;
using U=uint64_t;
static vector<U> out;
static int pc(int s){return __builtin_popcount(s);}
static int ix(int i,int j){if(i>j)swap(i,j);return j*(j-1)/2+i;}
static void unpack(int n,U k,int*a){
    for(int i=0;i<n;i++)a[i]=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++)if(k&(U(1)<<ix(i,j))){
        a[i]|=1<<j;a[j]|=1<<i;
    }
}
static U refine(int n,const int*a,array<int,12> p,int m){
    while(m<n){
        U sig[12]={};
        for(int i=0;i<n;i++)for(int j=0;j<m;j++)sig[i]=(sig[i]<<4)|pc(a[i]&p[j]);
        array<int,12> q{};int t=0;
        for(int j=0;j<m;j++){
            int vs[12],k=0;
            for(int s=p[j];s;s&=s-1)vs[k++]=__builtin_ctz(s);
            sort(vs,vs+k,[&](int x,int y){return sig[x]<sig[y];});
            for(int i=0;i<k;i++){
                if(!i||sig[vs[i]]!=sig[vs[i-1]])++t;
                q[t-1]|=1<<vs[i];
            }
        }
        if(t==m)break;
        p=q;m=t;
    }
    if(m==n){
        U k=0;
        for(int j=1;j<n;j++)for(int i=0;i<j;i++)
            if(a[__builtin_ctz(p[j])]&p[i])k|=U(1)<<ix(i,j);
        return k;
    }
    int t=-1;
    for(int j=0;j<m;j++)if(pc(p[j])>1&&(t<0||pc(p[j])<pc(p[t])))t=j;
    U best=~U(0);int done=0;
    for(int s=p[t];s;s&=s-1){
        int v=__builtin_ctz(s);bool twin=false;
        for(int h=done;h;h&=h-1){
            int w=__builtin_ctz(h);
            if(!((a[v]^a[w])&~((1<<v)|(1<<w)))){twin=true;break;}
        }
        if(twin)continue;
        done|=1<<v;
        auto q=p;
        for(int j=m;j>t+1;j--)q[j]=q[j-1];
        q[t]=1<<v;q[t+1]=p[t]^q[t];
        best=min(best,refine(n,a,q,m+1));
    }
    return best;
}
static U canon(int n,const int*a){
    array<int,12> p{};p[0]=(1<<n)-1;return refine(n,a,p,1);
}
extern "C" U canonical(int n,U k){int a[12];unpack(n,k,a);return canon(n,a);}
static bool conn(int allowed,const int*a){
    int seen=0,front=allowed&-allowed;
    while(front){seen|=front;int nb=0;
        for(int h=front;h;h&=h-1)nb|=a[__builtin_ctz(h)];
        front=nb&allowed&~seen;
    }
    return seen==allowed;
}
extern "C" size_t down(int n,const U*parents,size_t count){
    unordered_set<U> keys,raw;
    for(size_t h=0;h<count;h++){
        U k=parents[h];int a[12];unpack(n,k,a);
        for(int j=1;j<n;j++)for(int s=a[j]&((1<<j)-1);s;s&=s-1){
            int i=__builtin_ctz(s);
            if(pc(a[i])==1||pc(a[j])==1)continue;
            U x=k^(U(1)<<ix(i,j));if(!raw.insert(x).second)continue;
            a[i]^=1<<j;a[j]^=1<<i;
            if(conn((1<<n)-1,a))keys.insert(canon(n,a));
            a[i]^=1<<j;a[j]^=1<<i;
        }
    }
    out.assign(keys.begin(),keys.end());sort(out.begin(),out.end());return out.size();
}
extern "C" size_t extend(int n,const U*parents,size_t count,const U*good,int blocks,U*stats){
    unordered_set<U> hits;int m=n-1,lim=1<<m,stride=1<<n;
    for(size_t h=0;h<count;h++){
        int a[12],deg[12],noncut=0;unpack(m,parents[h],a);
        for(int i=0;i<m;i++){
            deg[i]=pc(a[i]);if(conn((lim-1)^(1<<i),a))noncut|=1<<i;
        }
        int small[13]={},equal[13]={};
        for(int d=2;d<=m;d++)for(int i=0;i<m;i++)if(noncut&(1<<i)){
            if(deg[i]+1<d)small[d]|=1<<i;
            if(deg[i]+1==d)equal[d]|=1<<i;
        }
        for(int s=1;s<lim;s++){
            int d=pc(s);
            if(d>=2&&(small[d]||(equal[d]&~s)))continue;
            ++stats[0];
            int stars[12],ns=0,nh=0;
            if(d>=2&&d<=5){stars[ns++]=s;nh+=d>=4;}
            for(int i=0;i<m;i++){
                int b=(s>>i)&1,k=deg[i]+b;
                if(k>=2&&k<=5){stars[ns++]=a[i]|(b<<m);nh+=k>=4;}
            }
            if(nh<2)continue;
            ++stats[1];
            bool sat=false;
            for(int b=0;b<blocks;b++){
                const U*g=good+(size_t)b*stride;U z=~U(0);
                for(int i=0;i<ns&&z;i++)z&=g[stars[i]];
                if(z){sat=true;break;}
            }
            if(!sat){
                ++stats[2];int x[12];
                for(int i=0;i<m;i++)x[i]=a[i]|(((s>>i)&1)<<m);
                x[m]=s;hits.insert(canon(n,x));
            }
        }
    }
    out.assign(hits.begin(),hits.end());sort(out.begin(),out.end());return out.size();
}
extern "C" void result(U*dst){copy(out.begin(),out.end(),dst);}
'''

def bit(i,j):
    if i>j:
        i,j=j,i
    return 1<<(j*(j-1)//2+i)

def graph(n,key):
    key=int(key)
    g=nx.empty_graph(n)
    g.add_edges_from((i,j) for j in range(1,n) for i in range(j) if key&bit(i,j))
    return g

def result(k):
    x=np.empty(k,dtype=np.uint64)
    lib.result(x)
    return x

def parents(n):
    k=bit(0,1)|bit(0,2)|bit(1,2)
    for i in range(3,n):
        k|=bit(0,i)|bit(1,i)|bit(i-1,i)
    first=lib.canonical(n,k)
    seen,q={first},[first]
    while q:
        k=q.pop()
        g=graph(n,k)
        ok,e=nx.check_planarity(g)
        assert ok
        for u,v in g.edges():
            a=e.next_face_half_edge(u,v)[1]
            b=e.next_face_half_edge(v,u)[1]
            if not g.has_edge(a,b):
                h=lib.canonical(n,k^bit(u,v)^bit(a,b))
                if h not in seen:
                    seen.add(h)
                    q.append(h)
    x=np.array(sorted(seen),dtype=np.uint64)
    layers=[x]
    while len(x):
        x=result(lib.down(n,x,len(x)))
        if len(x):
            layers.append(x)
    return np.concatenate(layers),len(seen)

def tables(n):
    rows=np.zeros((1,1),dtype=np.uint8)
    for _ in range(1,n):
        top=rows.max(axis=1)
        rows=np.concatenate([np.column_stack((q,np.full(len(q),v,dtype=np.uint8)))
                             for v in range(4) if len(q:=rows[top+1>=v])])
    np.random.default_rng(1404).shuffle(rows,axis=0)
    bits=np.uint8(1)<<rows
    pop=np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
    B=(len(rows)+63)//64
    tab=np.zeros((1<<n,B),dtype="<u8")
    buf=np.zeros(8*B,dtype=np.uint8)
    for d in range(2,6):
        for S in combinations(range(n),d):
            v=pop[np.bitwise_or.reduce(bits[:,S],axis=1)]>=min(3,d)
            x=np.packbits(v,bitorder="little")
            buf[:len(x)]=x
            tab[sum(1<<j for j in S)]=buf.view("<u8")
    return np.ascontiguousarray(tab.T),rows

def embeddings(G):
    E={tuple(sorted(e)) for e in G.edges()}
    a,b=max(E,key=lambda e:(sum(G.degree(x) for x in e),e))
    E.remove((a,b))
    seen,ops={a,b},[]
    while E:
        inside=[e for e in E if set(e)<=seen]
        if inside:
            u,v=min(inside)
            leaf=False
        else:
            e=max((e for e in E if set(e)&seen),
                  key=lambda e:(len(set(G[next(x for x in e if x not in seen)])&seen),e))
            u,v=e if e[0] in seen else e[::-1]
            seen.add(v)
            leaf=True
        E.remove(tuple(sorted((u,v))))
        ops.append((u,v,leaf))
    def rec(F,t):
        if t==len(ops):
            yield F
            return
        u,v,leaf=ops[t]
        for h,f in enumerate(F):
            if u not in f or (not leaf and v not in f):
                continue
            other=F[:h]+F[h+1:]
            for i,x in enumerate(f):
                if x!=u:
                    continue
                if leaf:
                    yield from rec(other+(f[:i+1]+(v,u)+f[i+1:],),t+1)
                else:
                    for j,y in enumerate(f):
                        if y==v:
                            k,l=sorted((i,j))
                            yield from rec(other+(f[k:l+1],f[l:]+f[:k+1]),t+1)
    yield from rec(((a,b),),0)

def fill_face(walk,locked,original):
    f=list(walk)
    forced,triangles=set(),[]
    while len(f)>3:
        i=next((i for i,v in enumerate(f) if v in locked),None)
        if i is None:
            break
        a,x,b=f[i-1],f[i],f[(i+1)%len(f)]
        e=tuple(sorted((a,b)))
        if a==b or a in locked or b in locked or e in original or e in forced:
            return None
        forced.add(e)
        triangles.append((a,x,b))
        del f[i]
    if len(f)==3:
        assert len(set(f))==3
        triangles.append(tuple(f))
    elif len(set(f))==len(f):
        triangles.extend((a,f[(i+1)%len(f)],-1) for i,a in enumerate(f))
    else:
        for i,a in enumerate(f):
            j=(i+1)%len(f)
            triangles.extend(((a,f[j],~j),(a,~j,~i),(~i,~j,~len(f))))
    return frozenset(forced),triangles

def cover(clashes):
    if not clashes:
        return 0
    return 1+min(cover([e for e in clashes if v not in e]) for v in clashes[0])

def certify(G,F,info,outer,locked):
    faces=[F[outer]]
    fresh=len(G)
    for h,entry in enumerate(info):
        if h==outer:
            continue
        ren={}
        for f in entry[1]:
            for x in f:
                if x<0 and x not in ren:
                    ren[x]=fresh
                    fresh+=1
            faces.append(tuple(ren.get(x,x) for x in f))
    H=nx.Graph()
    darts=Counter((f[i-1],x) for f in faces for i,x in enumerate(f))
    assert all(x!=y and c==darts[y,x]==1 for (x,y),c in darts.items())
    H.add_edges_from(darts)
    assert nx.is_connected(H) and len(H)-H.number_of_edges()+len(faces)==2
    assert all(len(f)==len(set(f))==3 for f in faces[1:])
    for v in H:
        turns={f[i-1]:f[(i+1)%len(f)] for f in faces for i,x in enumerate(f) if x==v}
        x=next(iter(H[v]))
        cycle=set()
        while x not in cycle:
            cycle.add(x)
            x=turns[x]
        assert cycle==set(H[v])
    assert all(set(H[v])==set(G[v]) for v in locked)
    from pysat.solvers import Solver
    var=lambda v,c:1+4*v+c
    with Solver(name="g3") as sat:
        for v in H:
            sat.add_clause([var(v,c) for c in range(4)])
            for a,b in combinations(range(4),2):
                sat.add_clause([-var(v,a),-var(v,b)])
        for v in H:
            k=min(3,H.degree(v))
            for C in combinations(range(4),k-1):
                sat.add_clause([var(w,c) for w in H[v] for c in range(4) if c not in C])
        assert not sat.solve()
    print("COUNTEREXAMPLE outer_then_bounded",faces,"locked",sorted(locked),
          "independent unrestricted final map count",0,flush=True)

def labeled_counts(G,T,L):
    n=len(G)
    hist=np.zeros(1<<len(T),dtype=np.int64)
    drop=Counter()
    pop=np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
    for start in range(0,4**n,65536):
        end=min(start+65536,4**n)
        c=((np.arange(start,end,dtype=np.uint32)[:,None] >>
            (2*np.arange(n,dtype=np.uint32)))&3).astype(np.uint8)
        b=np.uint8(1)<<c
        ok={v:pop[np.bitwise_or.reduce(b[:,list(G[v])],axis=1)]>=min(3,G.degree(v))
            for v in T+L}
        z=reduce(and_,(ok[v] for v in L),np.ones(len(c),bool))
        mask=sum(ok[v].astype(np.uint8)<<i for i,v in enumerate(T))
        hist+=np.bincount(mask[z],minlength=len(hist))
        for v in L:
            drop[v]+=int(np.logical_and.reduce([a for w,a in ok.items() if w!=v]).sum())
    assert hist[-1]==0 and all(drop[v]>0 for v in L)
    assert all(hist[(len(hist)-1)^(1<<i)]>0 for i in range(len(T)))
    return hist.tolist(),dict(sorted(drop.items()))

def analyze(n,keys,rows):
    ALL=(1<<len(rows))-1
    @cache
    def neq(i,j):
        return int.from_bytes(np.packbits(rows[:,i]!=rows[:,j],bitorder="little").tobytes(),"little")
    @cache
    def clique(S):
        return reduce(and_,(neq(i,j) for i,j in combinations(S,2)),ALL)
    @cache
    def triples(S):
        return tuple(clique(C) for C in combinations(S,3))
    @cache
    def star(S):
        return clique(S) if len(S)<=3 else reduce(or_,triples(S),0)
    stats,types,dist,choices=Counter(),Counter(),Counter(),Counter()
    examples={}
    for key in keys:
        G=graph(n,key)
        N=[tuple(sorted(G[v])) for v in G]
        low=[v for v in G if len(N[v]) in (2,3)]
        high=[v for v in G if len(N[v]) in (4,5)]
        lowrows=[((),ALL)]
        for v in low:
            a=clique(N[v])
            lowrows += [(S+(v,),z&a) for S,z in lowrows]
        full=lowrows[-1][1]
        assert not (full & reduce(and_,(star(N[v]) for v in high),ALL))
        markings=[]
        for k in (2,3):
            for T in combinations(high,k):
                zt=reduce(and_,(star(N[v]) for v in T),ALL)
                if zt & full:
                    continue
                omit=[reduce(and_,(star(N[w]) for w in T if w!=v),ALL) for v in T]
                small=[]
                for L,z in lowrows:
                    if z & zt or any(m.issubset(L) for m in small):
                        continue
                    small.append(frozenset(L))
                    if not all(z & a for a in omit):
                        continue
                    for pick in product(*(triples(N[v]) for v in T)):
                        assert not reduce(and_,pick,z)
                        choices[k]+=1
                    markings.append((T,L,frozenset(T+L)))
                    types[k,len(L)]+=1
                    if not all(full & a for a in omit):
                        stats["hidden_by_all_low"]+=1
        if not markings:
            continue
        stats["coupled_cores"]+=1
        original=frozenset(tuple(sorted(e)) for e in G.edges())
        best=[n*n]*len(markings)
        for F in embeddings(G):
            assert len(F)==2-n+G.number_of_edges()
            stats["embedding_presentations"]+=1
            for j,(T,L,lock) in enumerate(markings):
                stats["outer_face_markings"]+=len(F)
                info=[fill_face(f,lock,original) for f in F]
                bad={h for h,a in enumerate(info) if a is None}
                clash=[(a,b) for a,b in combinations(range(len(F)),2)
                       if a not in bad and b not in bad and info[a][0]&info[b][0]]
                holes=len(bad)+cover(clash)
                best[j]=min(best[j],holes)
                if holes<=1:
                    h=next(h for h in range(len(F))
                           if bad.issubset({h}) and all(h in e for e in clash))
                    certify(G,F,info,h,lock)
                    return True
                rank=(holes,len(lock),int(key),T,L)
                if len(T) not in examples or rank<examples[len(T)][0]:
                    examples[len(T)]=(rank,F,sorted(bad),clash)
        for j,(T,L,_) in enumerate(markings):
            dist[len(T),best[j]]+=1
    print("order",n,"stats",dict(stats),"markings_by_(target_count,low_count)",
          dict(sorted(types.items())),"blocked_triple_choices",dict(choices),
          "markings_by_(target_count,minimum_unfilled_faces)",dict(sorted(dist.items())),
          flush=True)
    for k,(rank,F,bad,clash) in sorted(examples.items()):
        holes,_,key,T,L=rank
        G=graph(n,key)
        hist,drop=labeled_counts(G,T,L)
        print("control",n,"edges",sorted(tuple(sorted(e)) for e in G.edges()),"T",T,"L",L,
              "faces",F,"unfillable",bad,"clashes",clash,"minimum_unfilled",holes,
              "labeled_maps_by_exact_target_pass_mask_under_L",hist,
              "labeled_maps_all_targets_after_dropping_low",drop,flush=True)
    return False

with TemporaryDirectory(prefix="star-enum-") as tmp:
    path=Path(tmp)
    (path/"gen.cpp").write_text(cpp)
    subprocess.run(["c++","-O3","-std=c++17","-shared","-fPIC",str(path/"gen.cpp"),
                    "-o",str(path/"lib.so")],check=True)
    lib=ct.CDLL(str(path/"lib.so"))
    ptr=np.ctypeslib.ndpointer(np.uint64,flags="C_CONTIGUOUS")
    lib.canonical.argtypes=[ct.c_int,ct.c_uint64]
    lib.canonical.restype=ct.c_uint64
    lib.down.argtypes=[ct.c_int,ptr,ct.c_size_t]
    lib.down.restype=ct.c_size_t
    lib.extend.argtypes=[ct.c_int,ptr,ct.c_size_t,ptr,ct.c_int,ptr]
    lib.extend.restype=ct.c_size_t
    lib.result.argtypes=[ptr]
    lib.result.restype=None
    start=time.monotonic()
    for n in (10,11):
        p,maxcount=parents(n-1)
        print("parent order",n-1,"maximal",maxcount,"all connected planar",len(p),
              "elapsed",round(time.monotonic()-start,1),flush=True)
        if n==10:
            assert len(p)==71885
        tab,rows=tables(n)
        stats=np.zeros(3,dtype=np.uint64)
        hit=result(lib.extend(n,p,len(p),tab,len(tab),stats))
        del tab,p
        keys=[int(k) for k in hit if nx.check_planarity(graph(n,k))[0]]
        print("order",n,"color_orbits",len(rows),"presentations/eligible/full-unsat",
              stats.tolist(),"distinct_full_unsat_before/after_planarity",len(hit),len(keys),
              "elapsed",round(time.monotonic()-start,1),flush=True)
        if n==10:
            assert len(keys)==124
        if analyze(n,keys,rows):
            break
```
