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
    path=nx.shortest_path(D,*pair); neg={D[x][y]["primal"] for x,y in zip(path,path[1:])}
    H=nx.Graph()
    for x,y in own:
        for s in (0,1): H.add_edge(x+38*s,y+38*(s^((x,y) in neg)))
    core=sorted(v for v in H if H.degree(v)!=2); ix={v:i for i,v in enumerate(core)}
    K=nx.Graph();K.add_nodes_from(range(len(core)));seg=[]
    for u in core:
        for t in H[u]:
            p=[u,t]
            while p[-1] not in ix: p.append(next(x for x in H[p[-1]] if x!=p[-2]))
            if u<p[-1]:
                a,b=ix[u],ix[p[-1]];assert not K.has_edge(a,b)
                K.add_edge(a,b,length=len(p)-1);seg.append((a,b,p))
    return H,K,sorted(seg),core,neg

# Independently verify the previously best example on its actual vertices.
H,_,_,_,neg=setup((0,1))
F=[(25,26),(26,27),(63,64),(73,74),(0,10),(9,10),(25,35),(38,48),(47,48)]
S={38,*range(48,76)}
def oddg(G):
    P=nx.Graph()
    for u,v in G.edges:
        for s in (0,1):P.add_edge((u,s),(v,1-s))
    return min(nx.shortest_path_length(P,(v,0),(v,1)) for v in G)
R=H.copy();T=S.copy()
for j,(u,v) in enumerate(F):
    a=76+2*j;b=a+1;R.remove_edge(u,v);nx.add_path(R,[u,a,b,v])
    if u in S and v in S:T.update((a,b))
def independence(G):return max(map(len,nx.find_cliques(nx.complement(G))))
assert nx.check_planarity(R)[0] and len(set(F))==len(F)
assert (len(S),independence(H.subgraph(S)),len(T),independence(R.subgraph(T)))==(29,13,35,16)
print("independent near-miss verification: swap",sorted(neg),"seed/final odd girth",
      oddg(H),oddg(R),"final vertices/edges",len(R),R.number_of_edges(),
      "cleared seed W,M,C = 29,13,3; repaired W,M = 35,16",flush=True)

H,K,seg,core,neg=setup((0,6));n=len(K)
hard=[(1<<a)|(1<<b) for a,b,p in seg if len(p)==2]
sm=[(1<<a)|(1<<b) for a,b,p in seg if len(p)>2]
q=[(len(p)-2)//2 for a,b,p in seg if len(p)>2]
def bits(m):
    while m:
        t=m&-m;yield t.bit_length()-1;m^=t
def subs(m):
    s=m
    while True:
        yield s
        if not s:break
        s=(s-1)&m
def allowed(m):return not any(m&h==h for h in hard)
states=[0]
for v in range(n):
    nei=sum(1<<i for i in K[v] if K[v][i]["length"]==1)
    states += [s|1<<v for s in states if not s&nei]
# Prefer a decomposition that splits the hard instance along small stable
# separators; diversify both the bags and Fourier elimination order on retry.
rng=Random(1706)
pool={}
for it in range(420):
    J=nx.Graph()
    perm=list(K)
    if it:rng.shuffle(perm)
    J.add_nodes_from(perm);J.add_edges_from(K.edges)
    _,tree=nx.approximation.treewidth_min_fill_in(J)
    bags=tuple(sorted(sum(1<<i for i in b) for b in tree if not any(b<c for c in tree)))
    if bags in pool:continue
    bs=[tuple(t for t in subs(b) if allowed(t)) for b in bags]
    mon=sorted(set().union(*bs))
    # Count separator configurations in a genuine junction tree.
    inter=[sum(allowed(t) for t in subs(sum(1<<i for i in a&b))) for a,b in tree.edges]
    score=(max(inter),sum(x*x for x in inter),max(map(len,bs)),len(mon))
    pool[bags]=(score,bs,mon)
decs=sorted(pool,key=lambda b:pool[b][0])
assert decs
print("remaining pair: decompositions",len(decs),"best separator scores",
      [pool[b][0] for b in decs[:3]],flush=True)

cpp=r'''
#include <algorithm>
#include <cassert>
#include <climits>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <tuple>
#include <vector>
using namespace std;using U=uint64_t;
struct Row{vector<long long>a;vector<U>z;};
void readb(void*p,size_t n){cin.read((char*)p,n);assert(cin);}
int main(int argc,char**argv){
 int mode=atoi(argv[1]);int H[6];readb(H,sizeof H);
 int n=H[0],k=H[1],N=H[2],ng=H[3],nf=H[4],L=(ng+63)/64;
 vector<int> free(nf);readb(free.data(),nf*4);
 vector<Row>R(n);
 for(auto&r:R){r.a.resize(k);r.z.resize(L);readb(r.a.data(),k*8);readb(r.z.data(),L*8);}
 for(int dim=k-1;!free.empty();--dim){
  n=R.size();int B=(n+63)/64;
  cerr<<free.size()<<":"<<n<<" ";
  if(n>20000)return 3;
  vector<vector<int>>nz(n);vector<U>hit((size_t)ng*B);
  for(int a=0;a<n;++a)for(int l=0;l<L;++l){U x=R[a].z[l];if(x)nz[a].push_back(l);
   while(x){int v=l*64+__builtin_ctzll(x);x&=x-1;hit[(size_t)v*B+a/64]|=U(1)<<(a%64);}}
  vector<tuple<long long,int,int>> candidates;
  for(int j:free){
   int p=0,q=0;for(auto&r:R){p+=r.a[j]>0;q+=r.a[j]<0;}
   candidates.emplace_back((long long)p*q-p-q,j,n-p-q);}
  stable_sort(candidates.begin(),candidates.end(),[](auto a,auto b){return get<0>(a)<get<0>(b);});
  vector<int>tight(L),gl(64);vector<U>t(L);
  vector<int>last(n,-1);
  auto ridge=[&](int a,int b){
   if(nz[a].size()>nz[b].size())swap(a,b);
   int cnt=0,nt=0,ns=0;bool point=false;
   for(int l:nz[a]){
    U x=R[a].z[l]&R[b].z[l];
    if(x){t[l]=x;tight[nt++]=l;cnt+=__builtin_popcountll(x);
     int v=64*l+__builtin_ctzll(x);point|=v<N;if(ns<8)gl[ns++]=v;}}
   if(!point||cnt<dim-1)return false;
   auto missing=[&](int s){for(int i=0;i<nt;++i){int l=tight[i];U v=t[l]&~R[s].z[l];
    if(v)return 64*l+__builtin_ctzll(v);}return -1;};
   if(last[a]>=0&&last[a]!=b&&missing(last[a])<0)return false;
   for(int h=0;h<B;++h){
    U c=~U(0);for(int i=0;i<ns&&c;++i)c&=hit[(size_t)gl[i]*B+h];
    if(a/64==h)c&=~(U(1)<<(a%64));if(b/64==h)c&=~(U(1)<<(b%64));
    while(c){int s=64*h+__builtin_ctzll(c),v=missing(s);
     if(v<0){last[a]=s;return false;}
     c&=hit[(size_t)v*B+h];if(ns<64)gl[ns++]=v;}}
   return true;};
  int best=INT_MAX,jbest=-1;vector<pair<int,int>> win;
  int trials=mode==0?1:(n<350?12:(n<900?5:2));
  vector<signed char>memo;if(trials>1&&n<1500)memo.assign((size_t)n*n,-1);
  for(int ci=0;ci<(int)candidates.size()&&ci<trials;++ci){
   auto [raw,j,zero]=candidates[ci];if(zero>=best)continue;
   if(ci&&raw>max(250LL,8*max(1LL,get<0>(candidates[0]))))break;
   vector<int>P,Q;for(int a=0;a<n;++a){if(R[a].a[j]>0)P.push_back(a);if(R[a].a[j]<0)Q.push_back(a);}
   if(P.size()>Q.size())swap(P,Q);
   vector<pair<int,int>> good;
   for(int a:P){for(int b:Q){
     bool pass;if(!memo.empty()){auto &m=memo[(size_t)min(a,b)*n+max(a,b)];
      if(m<0)m=ridge(a,b);pass=m;}else pass=ridge(a,b);
     if(pass)good.emplace_back(a,b);
    }if(zero+(int)good.size()>=best)break;}
   if(zero+(int)good.size()<best){best=zero+good.size();jbest=j;win.swap(good);}
  }
  assert(jbest>=0);free.erase(find(free.begin(),free.end(),jbest));
  vector<Row>out;out.reserve(best);
  for(auto&r:R)if(!r.a[jbest])out.push_back(r);
  for(auto [a,b]:win){
   long long x=llabs(R[b].a[jbest]),y=llabs(R[a].a[jbest]),d=gcd(x,y);x/=d;y/=d;
   Row r;r.a.resize(k);r.z.resize(L);d=0;
   for(int i=0;i<k;++i){__int128 v=(__int128)x*R[a].a[i]+(__int128)y*R[b].a[i];
    assert(v<=LLONG_MAX&&v>-LLONG_MAX);r.a[i]=(long long)v;d=gcd(d,r.a[i]);}
   assert(d);for(auto&v:r.a)v/=d;
   for(int l=0;l<L;++l)r.z[l]=R[a].z[l]&R[b].z[l];
   out.push_back(move(r));}
  R.swap(out);
 }
 for(auto&r:R){for(auto x:r.a)cout<<x<<" ";cout<<"\n";}
}
'''
def inputdata(bags,attempt):
    _,bs,mon=pool[bags]
    cols=mon+[-1-j for j in range(len(sm))]; idx={m:i for i,m in enumerate(cols)}
    st=np.array(states,dtype=np.int64)
    N=len(st);ng=N+len(sm);full=(1<<ng)-1
    def row(coeff):
        r=[0]*len(cols)
        for m,x in coeff.items():r[idx[m]]=x
        return tuple(r)
    rows={}
    for b,S in zip(bags,bs):
        for s in S:
            r=row({t:(-1)**((t^s).bit_count()) for t in S if t&s==s})
            rows[r]=full^int.from_bytes(np.packbits((st&b)==s,bitorder="little").tobytes(),"little")
    for j,m in enumerate(sm):rows[row({-1-j:1,m:-1})]=full^(1<<(N+j))
    rr=[];zz=[]
    for r,z in sorted(rows.items(),key=lambda x:-x[1].bit_count()):
        if not any(z&h==z for h in zz):rr.append(r);zz.append(z)
    free=[idx[m] for m in mon if m.bit_count()>1];Random(19*attempt+5).shuffle(free)
    L=(ng+63)//64
    inp=np.array([len(rr),len(cols),N,ng,len(free),0]+free,dtype=np.int32).tobytes()
    inp+=b"".join(np.array(r,dtype=np.int64).tobytes()+z.to_bytes(8*L,"little") for r,z in zip(rr,zz))
    return inp,idx

ids={(a,b):j for j,(a,b,p) in enumerate(seg)}
cycles=set()
for root in K:
    def dfs(p,L,F):
        for v,attr in K[p[-1]].items():
            d=L+attr["length"]
            if d>11:continue
            f=F|1<<ids[edge(p[-1],v)]
            if v==root and len(p)>=3 and d%2:
                assert d==11;cycles.add(f)
            elif v>root and v not in p:dfs(p+[v],d,f)
    dfs([root],0,0)
cycles=sorted(cycles)
def repairs():
    masks=[sum(1<<i for i,r in enumerate(cycles) if r>>j&1) for j in range(len(seg))]
    def search(left,av,ch,once,twice):
        if not left:yield ch;return
        cand=min((cycles[i]&av for i in bits(left)),key=int.bit_count)
        for j in bits(cand):
            av^=1<<j;q=masks[j];nxt=ch+(j,);dup=twice|(once&q)
            if all(masks[g]&~dup for g in nxt):
                yield from search(left&~q,av,nxt,once|q,dup)
    yield from search((1<<len(cycles))-1,(1<<len(seg))-1,(),0,0)
reps=list(repairs());lens=[len(p)-1 for a,b,p in seg]
mult=[prod(lens[j] for j in f) for f in reps]
assert len(cycles)==12 and sum(mult)==282390879
print("verified outstanding labeled repair count:",sum(mult),flush=True)

def price(lines,idx):
    fac=[]
    for r in lines:
        w=[-r[idx[1<<v]] for v in range(n)];h=[r[idx[-1-j]] for j in range(len(sm))]
        if min(w+h)<0 or any(c>min(w[i] for i in bits(m)) for c,m in zip(h,sm)):continue
        M=r[idx[0]]+sum(a*b for a,b in zip(h,q));W=sum(w)+2*sum(a*b for a,b in zip(h,q))
        if not W or 11*(5*W-11*M)<-W:continue
        it=iter(h);cost=[min(w[a],w[b]) if len(p)==2 else next(it) for a,b,p in seg]
        fac.append((w,h,W,M,cost))
    # Verify every priced facet's tight bound independently, in integer arithmetic.
    st=np.array(states,dtype=np.int64)
    A=np.array([(st>>i)&1 for i in range(n)]+[v-((st&m)==m) for v,m in zip(q,sm)],dtype=np.int32).T
    for w,h,W,M,_ in fac:assert int((A@np.array(w+h,dtype=np.int32)).max())==M
    cost=np.array([f[-1]+[0] for f in fac],dtype=np.int32).T.copy()
    lim=int(cost.sum(axis=0).max());floor=Fraction(-1,11)
    vals=[[max(floor,Fraction(5*W-11*M-c,W)) for c in range(lim+1)] for _,_,W,M,_ in fac]
    levels=sorted(set().union(*map(set,vals)));di={v:i for i,v in enumerate(levels)}
    lut=np.array([[di[v] for v in vs] for vs in vals],dtype=np.int32)
    col=np.arange(len(fac)); hist=Counter();best=None;ex=None
    for t in range(0,len(reps),256):
        B=reps[t:t+256];sz=max(map(len,B))
        ix=np.array([list(f)+[len(seg)]*(sz-len(f)) for f in B])
        C=cost[ix[:,0]].copy()
        for k in range(1,sz):C+=cost[ix[:,k]]
        scores=lut[col[None,:],C];rank=scores.max(axis=1)
        for i,r in enumerate(rank):hist[levels[r]]+=mult[t+i]
        pos=int(rank.argmax());d=levels[rank[pos]]
        if best is None or d>best:
            best=d
            for j in np.flatnonzero(scores[pos]==rank[pos]):
                w,h,W,M,_=fac[j];c=int(C[pos,j])
                if Fraction(5*W-11*M-c,W)==d:ex=B[pos],w,h,W,M,c;break
            else:raise AssertionError
    f,w,h,W,M,c=ex
    print("remaining exact price: projected/competitive facets",len(lines),len(fac),
          "hist",[(str(v),k) for v,k in sorted(hist.items(),reverse=True)],flush=True)
    print("remaining optimum witness swap",sorted(neg),"F",
          [edge(seg[j][2][0],seg[j][2][1]) for j in f],"positive weights",
          sorted([(v,x) for v,x in zip(core,w) if x]+
                 [(v,x) for p,x in zip([p for a,b,p in seg if len(p)>2],h)
                  for v in p[1:-1] if x]),"W M C",W,M,c,flush=True)
    total=Counter({Fraction(a):b for a,b in [
        ("-1/29",799554570),("-1/21",8219384),("-1/20",2188348774),
        ("-3/53",89712),("-2/33",5372878),("-2/31",2769876),
        ("-3/44",452520),("-2/29",634080),("-1/14",73685236),
        ("-4/55",8748),("-4/53",114066934),("-5/64",142461),
        ("-1/12",55140704),("-3/35",149040),("-1/11",770011736)]})
    total.update(hist)
    print("ALL PAIRS:",sum(total.values()),"global maximum",max(total),
          "attainments",total[max(total)],"distinct optimal values",len(total),
          "global range",min(total),max(total),flush=True)

with TemporaryDirectory() as td:
    src=Path(td)/"ridge.cc";exe=Path(td)/"ridge";src.write_text(cpp)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","-march=native",
                    str(src),"-o",str(exe)],check=True)
    start=monotonic()
    for attempt,(idx0,mode,limit) in enumerate([(0,1,24),(1,0,12),(4,1,18),(9,0,12),
            (2,1,25),(18,1,18),(35,0,17),(7,1,26),(3,0,23),(15,1,25),(0,0,30),(23,1,30)]):
        remain=263-(monotonic()-start)
        if remain<2:break
        bags=decs[idx0%len(decs)];inp,idx=inputdata(bags,attempt)
        try:
            r=subprocess.run([exe,str(mode)],input=inp,capture_output=True,timeout=min(limit,remain))
        except subprocess.TimeoutExpired as x:
            print("retry",attempt,"last eliminated-variable counts/rows",
                  (x.stderr or b"")[-65:].decode(),flush=True)
            continue
        if r.returncode==3:
            print("retry: intermediate cap",attempt,flush=True);continue
        r.check_returncode()
        price([list(map(int,l.split())) for l in r.stdout.splitlines()],idx)
        break
    else:print("projection attempts exhausted; the independent all-pair C11 exclusion still holds")
```
