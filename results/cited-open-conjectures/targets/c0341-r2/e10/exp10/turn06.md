```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import prod
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
from time import monotonic
import shutil, subprocess
import numpy as np
import networkx as nx

# Accelerate exact Fourier elimination. Two facets generate a new projected
# facet precisely when their intersection is a ridge and their signs differ.
# Point/ray incidences decide this without a numerical rank tolerance.
cpp = r'''
#include <algorithm>
#include <cassert>
#include <climits>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t;
struct Row {vector<long long>a; vector<U>z;};
void readbytes(void*p,size_t n){cin.read((char*)p,n);assert(cin);}
int main(){
 int H[6];readbytes(H,sizeof(H));
 int n=H[0],k=H[1],N=H[2],ng=H[3],nf=H[4],L=(ng+63)/64;
 vector<int> free(nf);readbytes(free.data(),nf*4);
 vector<Row> R(n);
 for(auto&r:R){r.a.resize(k);r.z.resize(L);readbytes(r.a.data(),k*8);readbytes(r.z.data(),L*8);}
 for(int dim=k-1;!free.empty();--dim){
  n=R.size();int j=-1;long long best=LLONG_MAX;
  for(int c:free){long long p=0,q=0;for(auto&r:R){p+=r.a[c]>0;q+=r.a[c]<0;}
   auto score=p*q-p-q;if(score<best){best=score;j=c;}}
  free.erase(find(free.begin(),free.end(),j));
  vector<int>P,Q;vector<Row>out;
  for(int a=0;a<n;++a){if(R[a].a[j]>0)P.push_back(a);else if(R[a].a[j]<0)Q.push_back(a);else out.push_back(R[a]);}
  if(P.size()>Q.size())swap(P,Q);
  int B=(n+63)/64;
  vector<U>hit((size_t)ng*B);
  for(int a=0;a<n;++a){
   for(int l=0;l<L;++l){U b=R[a].z[l];while(b){int v=l*64+__builtin_ctzll(b);b&=b-1;hit[(size_t)v*B+a/64]|=U(1)<<(a%64);}}
  }
  vector<U>t(L);vector<int>g(64);
  auto miss=[&](int a){for(int l=0;l<L;++l){U v=t[l]&~R[a].z[l];if(v)return 64*l+__builtin_ctzll(v);}return -1;};
  for(int a:P){int last=-1;
   for(int b:Q){
    int cnt=0,ns=0;bool point=false;
    for(int l=0;l<L;++l){U v=t[l]=R[a].z[l]&R[b].z[l];
     cnt+=__builtin_popcountll(v);
     if(v){int x=64*l+__builtin_ctzll(v);point|=x<N;if(ns<8)g[ns++]=x;}}
    if(!point||cnt<dim-1)continue;
    if(last>=0&&last!=b&&miss(last)<0)continue;
    bool ridge=true;
    for(int h=0;h<B&&ridge;++h){
     U c=~U(0);for(int i=0;i<ns&&c;++i)c&=hit[(size_t)g[i]*B+h];
     if(a/64==h)c&=~(U(1)<<(a%64));if(b/64==h)c&=~(U(1)<<(b%64));
     while(c){int s=64*h+__builtin_ctzll(c),v=miss(s);
      if(v<0){last=s;ridge=false;break;}
      c&=hit[(size_t)v*B+h];if(ns<64)g[ns++]=v;
     }
    }
    if(!ridge)continue;
    long long x=llabs(R[b].a[j]),y=llabs(R[a].a[j]),d=gcd(x,y);x/=d;y/=d;
    Row r;r.a.resize(k);r.z=t;d=0;
    for(int i=0;i<k;++i){__int128 v=(__int128)x*R[a].a[i]+(__int128)y*R[b].a[i];
     assert(v<=LLONG_MAX&&v>-LLONG_MAX);r.a[i]=(long long)v;d=gcd(d,r.a[i]);}
    assert(d);for(auto&v:r.a)v/=d;out.push_back(move(r));
   }
  }
  R.swap(out);
 }
 for(auto&r:R){for(auto x:r.a)cout<<x<<" ";cout<<"\n";}
}
'''
def edge(u,v): return min(u,v),max(u,v)
def canon(p):
    return min(tuple(a[i:]+a[:i]) for a in (p,p[::-1]) for i in range(len(p)))
faces=[]
for s in (0,1):
    ps=[list(range(38))]
    for i in (1,2,3):
        x=(-i+s)%38; y=(x+9*i+1)%38
        p,=[p for p in ps if x in p and y in p]; ps.remove(p)
        a,b=sorted((p.index(x),p.index(y)))
        ps.extend([p[a:b+1],p[b:]+p[:a+1]])
    faces.extend(ps if not s else [p[::-1] for p in ps])
faces.sort(key=canon)
own=defaultdict(list)
for i,p in enumerate(faces):
    for j in range(len(p)): own[edge(p[j-1],p[j])].append(i)
D=nx.Graph()
for ed,(i,j) in sorted(own.items()): D.add_edge(i,j,primal=ed)
def setup(pair):
    path=nx.shortest_path(D,*pair)
    neg={D[x][y]["primal"] for x,y in zip(path,path[1:])}
    H=nx.Graph()
    for x,y in own:
        for s in (0,1): H.add_edge(x+38*s,y+38*(s^((x,y) in neg)))
    core=sorted(v for v in H if H.degree(v)!=2); ix={v:i for i,v in enumerate(core)}
    K=nx.Graph(); K.add_nodes_from(range(len(core))); seg=[]
    for u in core:
        for t in H[u]:
            p=[u,t]
            while p[-1] not in ix:
                p.append(next(x for x in H[p[-1]] if x!=p[-2]))
            if u<p[-1]:
                a,b=ix[u],ix[p[-1]]
                assert not K.has_edge(a,b) and len(p)%2==0
                K.add_edge(a,b,length=len(p)-1); seg.append((a,b,p))
    return K,sorted(seg),core,neg
def bits(m):
    while m:
        t=m&-m; yield t.bit_length()-1; m^=t
def subs(m):
    s=m
    while True:
        yield s
        if not s: break
        s=(s-1)&m
def facets(exe,K,seg,seed,timeout):
    n=len(K); hard=[(1<<a)|(1<<b) for a,b,p in seg if len(p)==2]
    sm=[(1<<a)|(1<<b) for a,b,p in seg if len(p)>2]
    q=[(len(p)-2)//2 for a,b,p in seg if len(p)>2]
    def allowed(m):return not any(m&h==h for h in hard)
    rng=Random(seed); score0=None
    for it in range(80):
        perm=list(K); rng.shuffle(perm)
        J=nx.Graph();J.add_nodes_from(perm);J.add_edges_from(K.edges)
        _,T=nx.approximation.treewidth_min_fill_in(J)
        bags=[sum(1<<i for i in b) for b in T if not any(b<c for c in T)]
        bags=sorted(bags)
        sets=[sorted(m for m in subs(b) if allowed(m)) for b in bags]
        mon=sorted(set().union(*sets))
        score=(max(map(len,sets)),len(mon),sum(len(s)**2 for s in sets))
        if score0 is None or score<score0: score0=score;bs=sets;bb=bags;mm=mon
    cols=mm+[-1-j for j in range(len(sm))]; idx={m:i for i,m in enumerate(cols)}
    states=[0]
    for v in range(n):
        nei=sum(1<<i for i in K[v] if K[v][i]["length"]==1)
        states += [s|1<<v for s in states if not s&nei]
    rng.shuffle(states)
    N=len(states); ng=N+len(sm); full=(1<<ng)-1
    st=np.array(states,dtype=np.int64)
    def row(coeff):
        r=[0]*len(cols)
        for m,x in coeff.items():r[idx[m]]=x
        return tuple(r)
    rows={}
    for b,S in zip(bb,bs):
        for s in S:
            r=row({t:(-1)**((t^s).bit_count()) for t in S if t&s==s})
            rows[r]=full^int.from_bytes(np.packbits((st&b)==s,bitorder="little").tobytes(),"little")
    for j,m in enumerate(sm): rows[row({-1-j:1,m:-1})]=full^(1<<(N+j))
    rr=[];zz=[]
    for r,z in sorted(rows.items(),key=lambda x:-x[1].bit_count()):
        if not any(z&h==z for h in zz): rr.append(r);zz.append(z)
    free=[idx[m] for m in mm if m.bit_count()>1]; L=(ng+63)//64
    inp=np.array([len(rr),len(cols),N,ng,len(free),0]+free,dtype=np.int32).tobytes()
    inp+=b"".join(np.array(r,dtype=np.int64).tobytes()+z.to_bytes(8*L,"little") for r,z in zip(rr,zz))
    out=subprocess.run([exe],input=inp,capture_output=True,timeout=timeout,check=True)
    fac=[]
    for line in out.stdout.splitlines():
        r=list(map(int,line.split())); w=[-r[idx[1<<v]] for v in range(n)]
        h=[r[idx[-1-j]] for j in range(len(sm))]
        if min(w+h)<0 or any(c>min(w[i] for i in bits(m)) for c,m in zip(h,sm)): continue
        M=r[idx[0]]+sum(a*b for a,b in zip(h,q)); W=sum(w)+2*sum(a*b for a,b in zip(h,q))
        if not W or 11*(5*W-11*M)<-W: continue
        it=iter(h)
        cost=[min(w[a],w[b]) if len(p)==2 else next(it) for a,b,p in seg]
        fac.append((w,h,W,M,cost))
    return fac,states,score0
def repairs(K,seg):
    ids={(a,b):j for j,(a,b,p) in enumerate(seg)}
    rows=set()
    for root in K:
        def dfs(p,L,F):
            for v,at in K[p[-1]].items():
                d=L+at["length"]
                if d>11:continue
                t=1<<ids[edge(p[-1],v)]
                if v==root and len(p)>=3 and d%2:
                    assert d==11;rows.add(F|t)
                elif v>root and v not in p:dfs(p+[v],d,F|t)
        dfs([root],0,0)
    rows=sorted(rows)
    masks=[sum(1<<i for i,r in enumerate(rows) if r>>j&1) for j in range(len(seg))]
    def search(left,av,ch,once,twice):
        if not left:yield ch;return
        cand=min((rows[i]&av for i in bits(left)),key=int.bit_count)
        for j in bits(cand):
            av^=1<<j; q=masks[j]; nxt=ch+(j,); dup=twice|(once&q)
            if all(masks[g]&~dup for g in nxt):
                yield from search(left&~q,av,nxt,once|q,dup)
    yield from search((1<<len(rows))-1,(1<<len(seg))-1,(),0,0)
def price(K,seg,fac):
    cost=np.array([f[-1]+[0] for f in fac],dtype=np.int32).T.copy()
    lim=int(cost.sum(axis=0).max()); floor=Fraction(-1,11)
    vals=[[max(floor,Fraction(5*W-11*M-c,W)) for c in range(lim+1)] for _,_,W,M,_ in fac]
    levels=sorted(set().union(*map(set,vals))); ldict={v:i for i,v in enumerate(levels)}
    lut=np.array([[ldict[v] for v in vs] for vs in vals],dtype=np.int32)
    col=np.arange(len(fac)); lens=[len(p)-1 for a,b,p in seg]
    hist=Counter(); best=-1; ex=None
    def batch(B):
        nonlocal best,ex
        size=max(map(len,B)); ix=np.array([list(f)+[len(seg)]*(size-len(f)) for f in B])
        C=cost[ix[:,0]].copy()
        for k in range(1,size):C+=cost[ix[:,k]]
        scores=lut[col[None,:],C]; rank=scores.max(axis=1)
        for f,r in zip(B,rank):hist[levels[r]]+=prod(lens[j] for j in f)
        pos=int(rank.argmax()); r=int(rank[pos])
        if r>best:
            best=r
            for j in np.flatnonzero(scores[pos]==r):
                w,h,W,M,_=fac[j]; c=int(C[pos,j])
                if Fraction(5*W-11*M-c,W)==levels[r]:
                    ex=B[pos],w,h,W,M,c;break
            else:raise AssertionError
    B=[]
    for f in repairs(K,seg):
        B.append(f)
        if len(B)==256:batch(B);B=[]
    if B:batch(B)
    return hist,ex

types=[]
for pair in combinations(range(8),2):
    K,seg,core,neg=setup(pair)
    for ps,J,*_ in types:
        if nx.is_isomorphic(K,J,edge_match=lambda a,b:a["length"]==b["length"]):
            ps.append(pair);break
    else:types.append(([pair],K,seg,core,neg))
# Finish cheap types first, including types not reached previously.
types.sort(key=lambda t:(t[0][0] in [(0,6),(0,7),(1,7)],t[0][0]))
with TemporaryDirectory() as td:
    src=Path(td)/"r.cc"; exe=Path(td)/"ridge";src.write_text(cpp)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","-march=native",str(src),"-o",str(exe)],check=True)
    total=Counter();missing=[];globalbest=None;start=monotonic()
    for ps,K,seg,core,neg in types:
        t0=monotonic()
        try:
            fac,states,stat=facets(exe,K,seg,23,min(32,max(1,270-(t0-start))))
        except subprocess.TimeoutExpired:
            missing.append(ps[0]);print("timeout",ps[0],flush=True);continue
        hist,ex=price(K,seg,fac)
        f,w,h,W,M,c=ex
        longs=[(a,b,(len(p)-2)//2) for a,b,p in seg if len(p)>2]
        assert M==max(sum(w[i] for i in bits(s))+
            sum(t*(q-int((s>>a&1) and (s>>b&1))) for t,(a,b,q) in zip(h,longs)) for s in states)
        for v,k in hist.items():total[v]+=k*len(ps)
        print(ps[0],"x",len(ps),"facets",len(fac),"best",max(hist),"hist",
              [(str(v),k) for v,k in sorted(hist.items(),reverse=True)],
              "seconds",round(monotonic()-t0,2),flush=True)
        if globalbest is None or max(hist)>globalbest:
            globalbest=max(hist)
            print("witness pair",ps[0],"swap",sorted(neg),"repair",
                  [edge(seg[j][2][0],seg[j][2][1]) for j in f],"positive weights",
                  sorted([(v,x) for v,x in zip(core,w) if x]+
                         [(v,x) for p,x in zip([p for a,b,p in seg if len(p)>2],h)
                          for v in p[1:-1] if x]),"W M C",W,M,c,flush=True)
    print("missing",missing,"priced physical sets",sum(total.values()),"global priced histogram",
          [(str(v),k) for v,k in sorted(total.items(),reverse=True)])
```
