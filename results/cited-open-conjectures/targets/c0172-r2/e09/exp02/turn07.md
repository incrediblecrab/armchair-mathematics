```python
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import defaultdict, Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil, struct, time

# Last expansion: arbitrary markings, using the exact same-geometry frontiers
# from turn 6. Intersect downward-closed profiles to certify whole boxes of
# independent markings. A failed box is split, never reported as an obstruction.
start_time=time.monotonic()
F=[s.split() for s in ("019 089 126 167 179 236 345 356 789",
                       "01c 123 13b 1bc 347 37b 456 467 78b 89b 9ab")]
L=[17,25,29,61,153,189,217,253]
R=[1024,1032,1824,1828,1830,1836,1838,1840,1844,1846,1852,1854,1968,1972,
   1974,1980,1982,2032,2036,2038,2044,2046]
marks=[L,sorted(L+[81]),sorted(L+[81]),R,[1792,1828,1830,1844,1846,1972,1974,2036,2038],R]
interval=[(0,6),(1,7),(0,7)]*2
source=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <vector>
#include <string>
using namespace std;
using U=uint32_t;
struct Rec{int rain,bad;U m;};
int pc(U x){return __builtin_popcount(x);}
void add(vector<U>& S,U x){
    for(auto y:S)if((y&x)==x)return;
    S.erase(remove_if(S.begin(),S.end(),[&](U y){return (y&x)==y;}),S.end());
    S.push_back(x);
}
int main(){
    for(int g=0;g<6;g++){
        int n,lo,hi,nf,K;cin>>n>>lo>>hi>>nf>>K;
        vector<int> nb(n),fv(nf),mark(K),cov(K);
        vector<U> force(K);
        vector<array<int,3>> f(nf);
        int k=hi-lo+1,port=((1<<k)-1)<<lo;vector<int> out;
        for(int i=0;i<n;i++)if(!(port>>i&1))out.push_back(i);
        for(int i=0;i<nf;i++){
            for(int& v:f[i]){cin>>v;fv[i]|=1<<v;}
            for(int v:f[i])nb[v]|=fv[i]^(1<<v);
        }
        for(int j=0;j<K;j++){
            cin>>mark[j];
            for(int i=0;i<nf;i++)if(mark[j]>>i&1)cov[j]|=fv[i];
            for(int i=0;i<k;i++)if(cov[j]>>(lo+i)&1)force[j]|=15u<<(4*i);
        }
        vector<int> c(n);U full=k==8?~0u:(1u<<(4*k))-1;
        auto visit=[&](auto&& self,int i,int count,U word)->void{
            if(i<k){
                for(int x=0;x<min(4,count+1);x++){
                    c[lo+i]=x;self(self,i+1,max(count,x+1),word|(U(x)<<(2*i)));
                }
                return;
            }
            vector<Rec> data;
            for(int z=0;z<(1<<(2*out.size()));z++){
                int a=z;for(int v:out){c[v]=a&3;a>>=2;}
                int r=0,d=0;U m=0;
                for(int j=0;j<nf;j++){
                    auto [a,b,e]=f[j];if(c[a]!=c[b]&&c[b]!=c[e]&&c[e]!=c[a])r|=1<<j;
                }
                for(int v=0;v<n;v++){
                    int mask=0;for(int b=nb[v];b;b&=b-1)mask|=1<<c[__builtin_ctz(b)];
                    if(port>>v&1)m|=U(pc(mask)>=3?15:mask)<<(4*(v-lo));
                    else if(pc(mask)<min(3,pc(nb[v])))d|=1<<v;
                }
                data.push_back({r,d,m});
            }
            for(int j=0;j<K;j++){
                vector<U> S;
                for(auto a:data)if(!(mark[j]&~a.rain)&&!(a.bad&~cov[j])){
                    U x=force[j]|a.m;add(S,x);if(x==full)break;
                }
                for(U x:S){
                    U row[4]={U(g),U(mark[j]),word,x};
                    if(fwrite(row,sizeof(U),4,stdout)!=4)exit(1);
                }
            }
        };
        visit(visit,0,0,0);
    }
}
'''
inp=[]
for g,(lo,hi) in enumerate(interval):
    s=g//3
    inp.extend([(10,13)[s],lo,hi,len(F[s]),len(marks[g])])
    inp.extend(int(c,16) for f in F[s] for c in f)
    inp.extend(marks[g])
with TemporaryDirectory(prefix="spokebox-",dir=".") as d:
    p=Path(d).resolve()
    (p/"gen.cc").write_text(source)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3",str(p/"gen.cc"),"-o",str(p/"gen")],check=True)
    data=subprocess.run([str(p/"gen")],input=" ".join(map(str,inp)).encode(),stdout=subprocess.PIPE,check=True).stdout
raw=defaultdict(lambda:defaultdict(list))
for g,m,w,x in struct.iter_unpack("=IIII",data):raw[g,m][w].append(x)
del data
totals=[sum(len(V) for m in M for V in raw[g,m].values()) for g,M in enumerate(marks)]
assert totals==[1506,1360,2688,22584,1833,40206],totals
def maxima(xs):
    a=[]
    for x in sorted(set(xs),key=int.bit_count,reverse=True):
        if not any((y&x)==x for y in a):a.append(x)
    return tuple(a)
@lru_cache(None)
def common(g,M):
    ds=sorted((raw[g,m] for m in M),key=len)
    if len(ds)==1:return ds[0]
    D={}
    for w in set(ds[0]).intersection(*(d.keys() for d in ds[1:])):
        V=ds[0][w]
        for d in ds[1:]:
            V=maxima(x&y for x in V for y in d[w])
        D[w]=V
    return D

P=list(permutations(range(4)))
PM={p:[sum(1<<p[c] for c in range(4) if z>>c&1) for z in range(16)] for p in P}
SAT=[15 if z.bit_count()>=3 else z for z in range(16)]
GOOD={k:{sum(x<<(4*i) for i,x in enumerate(z)) for z in product([7,11,13,14,15],repeat=k)} for k in (3,4)}
def canon(w):
    d={};return tuple(d.setdefault(x,len(d)) for x in w)
def reverse(t):
    g,h,r,M=t;return g,h,1-r,M
@lru_cache(None)
def paths(g,h,r):
    lo,hi=interval[g]
    p,q=tuple(range(h,lo-1,-1)),tuple(range(h,hi+1))
    return (q,p) if r else (p,q)
@lru_cache(None)
def sides(g,h,r):
    E={tuple(sorted((int(u,16),int(v,16)))) for f in F[g//3] for u,v in combinations(f,2)}
    deg=Counter(v for e in E for v in e)
    return tuple((len(w),frozenset((i,j) for i in range(len(w)) for j in range(i+2,len(w))
                  if tuple(sorted((w[i],w[j]))) in E),tuple(deg[v] for v in w)) for w in paths(g,h,r))
@lru_cache(None)
def compatible(a,b):
    k,c,d=sides(*a)[1]; l,e,f=sides(*b)[0]
    if k!=l or c&e:return False
    assert all(d[i]+f[i]-(1 if i==k-1 else 2)>=3 for i in range(1,k))
    return True
def legal(t,u):return compatible(t[:3],u[:3])
@lru_cache(None)
def rel(t):
    g,h,r,M=t;lo,hi=interval[g];p,q=paths(g,h,r);D=defaultdict(lambda:defaultdict(set))
    for w,V in common(g,M).items():
        c={v:(w>>(2*(v-lo)))&3 for v in range(lo,hi+1)}
        for perm in P:
            if perm[c[h]]:continue
            a=tuple(perm[c[v]] for v in p);b=tuple(perm[c[v]] for v in q);pm=PM[perm]
            for x in V:
                mask=lambda v:pm[(x>>(4*(v-lo)))&15]
                i=sum(mask(v)<<(4*j) for j,v in enumerate(p[1:]))
                o=sum(mask(v)<<(4*j) for j,v in enumerate(q[1:]))
                D[a][i].add((b,o,mask(h)))
    return {w:{n:tuple(sorted(S)) for n,S in A.items()} for w,A in D.items()}
@lru_cache(None)
def initial(t):
    return tuple(((w,m),S) for w,A in rel(t).items() if w==canon(w) for m,S in A.items())
@lru_cache(maxsize=60000)
def step(t,w,m):
    good=GOOD[len(w)-1]
    return frozenset(x for n,S in rel(t).get(w,{}).items() if (n|m) in good for x in S)
def rotations(ts):
    return tuple(ts[i:]+ts[:i] for i in range(len(ts)))
def necklace(ts):
    return min(rotations(ts)+rotations(tuple(reverse(t) for t in reversed(ts))))
def possible(ts):
    seq=min(rotations(ts),key=lambda path:len(initial(path[0])))
    for (a,n),S in initial(seq[0]):
        G=GOOD[len(a)-1]
        @lru_cache(None)
        def walk(i,w,m,h):
            if i==len(seq):return h==15 and w==a and (m|n) in G
            return any(walk(i+1,b,o,SAT[h|k]) for b,o,k in step(seq[i],w,m))
        if any(walk(1,b,o,h) for b,o,h in S):return True
    return False
@lru_cache(None)
def split(g,M):
    assert len(M)>1
    cand=[]
    for bit in range(len(F[g//3])):
        A=tuple(m for m in M if m>>bit&1);B=tuple(m for m in M if not(m>>bit&1))
        if A and B:cand.append((abs(len(A)-len(B)),bit,A,B))
    _,_,A,B=min(cand)
    return A,B
def key(t):
    g,h,r,M=t
    return (len(common(g,M))/max(1,min(len(raw[g,m]) for m in M)), -len(M))
def describe(ts):return [(('L','R')[g//3],interval[g],h,r,M) for g,h,r,M in ts]
class Budget(Exception):pass
deadline=start_time+265
def checktime():
    if time.monotonic()>deadline:raise Budget
covered=Counter()
@lru_cache(None)
def cover(seq):
    checktime()
    if possible(seq):
        covered["successful boxes"]+=1
        return True
    eligible=[i for i,t in enumerate(seq) if len(t[3])>1]
    if not eligible:
        print("Exact zero on singleton tables, cycle:",describe(seq),flush=True)
        return False
    i=min(eligible,key=lambda j:key(seq[j]))
    g,h,r,M=seq[i];covered["splits"]+=1
    return all(cover(necklace(seq[:i]+((g,h,r,Q),)+seq[i+1:])) for Q in split(g,M))
T=tuple((g,h,r,tuple(marks[g])) for g,(l,b) in enumerate(interval)
        for h in range(l+3,b-2) for r in range(2))
assert len(T)==16
def sat_audit(ts):
    from pysat.solvers import Glucose3
    pths=[paths(*t[:3]) for t in ts];n=1;sp=[]
    for p,q in pths:sp.append((0,*range(n,n+len(p)-1)));n+=len(p)-1
    fs=[];maps=[]
    for i,((g,h,r,(mark,)),(p,q)) in enumerate(zip(ts,pths)):
        m=dict(zip(p,sp[i]));m.update(zip(q,sp[(i+1)%len(ts)]));s=g//3
        for v in range((10,13)[s]):
            if v not in m:m[v]=n;n+=1
        maps.append(m)
        for j,f in enumerate(F[s]):
            a,b,c=(m[int(v,16)] for v in f)
            if mark>>j&1:fs.extend([(a,b,n),(b,c,n),(c,a,n)]);n+=1
            else:fs.append((a,b,c))
    adj=[set() for _ in range(n)]
    for f in fs:
        for a,b in combinations(f,2):adj[a].add(b);adj[b].add(a)
    C=[];lit=lambda v,c:1+4*v+c
    for v,N in enumerate(adj):
        C.append([lit(v,c) for c in range(4)])
        C.extend([-lit(v,a),-lit(v,b)] for a,b in combinations(range(4),2))
        for S in combinations(range(4),min(3,len(N))-1):
            C.append([lit(u,c) for u in sorted(N) for c in range(4) if c not in S])
    with Glucose3(bootstrap_with=C,with_proof=True) as ss:
        ok=ss.solve();print("independent unrestricted CNF",n,len(C),"SAT",ok,flush=True)
        if not ok:
            print("bounded faces",fs,"DRUP",ss.get_proof(),flush=True)
    return ok
original_cover=cover
@lru_cache(None)
def cover(seq):
    if all(len(t[3])==1 for t in seq) and not possible(seq):
        sat_audit(seq);raise SystemExit
    return original_cover(seq)

def small(lenslist):
    shapes=Counter();weight=Counter()
    for lens in lenslist:
        opts=[[t for t in T if tuple(len(x)-1 for x in paths(*t[:3]))==(a,b)]
              for a,b in zip(lens,lens[1:]+lens[:1])]
        for seq in product(*opts):
            if all(legal(a,b) for a,b in zip(seq,seq[1:]+seq[:1])):
                a=necklace(seq);shapes[a]+=1
                weight[a]+=1<<sum(len(F[t[0]//3]) for t in seq)
    count=w=0
    for i,a in enumerate(sorted(shapes)):
        assert cover(a);count+=shapes[a];w+=weight[a]
        if (i+1)%100==0:print("bounded progress",i+1,"/",len(shapes),"assignments certified",w,flush=True)
    print("lengths",lenslist,"dihedral shapes",len(shapes),"rooted oriented shapes",count,
          "rooted shape/marking tuples all certified",w,"cumulative box work",dict(covered),
          "elapsed",round(time.monotonic()-start_time,1),flush=True)

# For arbitrary lengths, use full joint masks from each intersection. Minimize
# reached relations only at identical terminal tiles and with the same first tile.
@lru_cache(None)
def states(t):
    B=tuple(sorted({(w,m,SAT[h|k]) for A in rel(t).values() for S in A.values() for w,m,h in S for k in range(16)}))
    return B,{b:i for i,b in enumerate(B)}
@lru_cache(None)
def seeds(t):
    I=states(t)[1]
    return tuple(sum(1<<I[b] for b in S) for a,S in initial(t))
@lru_cache(maxsize=100000)
def image(t,w,m,h):
    I=states(t)[1]
    return sum(1<<i for i in {I[b,o,SAT[h|k]] for b,o,k in step(t,w,m)})
@lru_cache(maxsize=160000)
def advance(u,v,z):
    B=states(u)[0];out=0
    while z:
        b=z&-z;out|=image(v,*B[b.bit_length()-1]);z-=b
    return out
@lru_cache(None)
def endings(t,v):
    by=defaultdict(list)
    for i,(w,m,h) in enumerate(states(v)[0]):
        if h==15:by[w].append((i,m))
    return tuple(sum(1<<i for i,m in by[w] if (n|m) in GOOD[len(w)-1]) for (w,n),S in initial(t))
def all_lengths(A):
    active=set(A);links=0;closed=0;depth=0
    while active:
        t=min(active,key=lambda a:(len(initial(a)),len(states(a)[0]),a))
        nxt={u:[v for v in sorted(active) if legal(u,v)] for u in active}
        front=[((t,),seeds(t))];ant=defaultdict(list)
        while front:
            nf=[]
            for path,M in front:
                checktime()
                u=path[-1]
                for v in nxt[u]:
                    N=tuple(advance(u,v,z) for z in M);seq=path+(v,);links+=1;depth=max(depth,len(seq))
                    if len(seq)>=3:
                        k=0;W=len(states(v)[0])
                        for x in reversed(N):k=(k<<W)|x
                        L=ant[v]
                        if any((e&k)==e for e in L):continue
                        if legal(v,t):
                            closed+=1
                            if not any(x&y for x,y in zip(N,endings(t,v))):return seq,(links,closed,depth)
                        L[:]=[e for e in L if (k&e)!=k];L.append(k)
                    nf.append((seq,N))
            front=nf
        active-={t,reverse(t)}
    return None,(links,closed,depth)
try:
    small([(3,3,3)])
    small([(3,4,3,4),(4,3,4,3)])
    for n in (3,4):
        mixed=[x for x in product((3,4),repeat=n) if
               all(not(a==b==4) for a,b in zip(x,x[1:]+x[:1]))
               and x not in ((3,3,3),(3,4,3,4),(4,3,4,3))]
        small(mixed)
    A=set(T);rounds=0
    while True:
        checktime();seq,stat=all_lengths(A)
        if seq is None:
            print("ARBITRARY MARKINGS, ALL MIXED LENGTHS CERTIFIED. directed grouped alphabet",len(A),
                  "failed abstraction rounds",rounds,"generated/checked/deepest",stat,
                  "elapsed",round(time.monotonic()-start_time,1),flush=True)
            break
        candidates=[t for t in seq if len(t[3])>1]
        if not candidates:
            sat_audit(seq);print("singleton cycle",describe(seq),flush=True);break
        g,h,r,M=min(candidates,key=key)
        # Split this marking group for both orientations and both possible hubs.
        change=[u for u in A if u[0]==g and u[3]==M]
        for u in change:
            A.remove(u);A.update(u[:3]+(Q,) for Q in split(g,M))
        rounds+=1
        if rounds<=5 or rounds%5==0:
            print("refinement",rounds,"alphabet",len(A),"abstract zero length",len(seq),
                  "work",stat,"elapsed",round(time.monotonic()-start_time,1),flush=True)
except Budget:
    print("TIME CAP: only completed family lines are exclusions; a failed intersection is not a zero return.",
          dict(covered),flush=True)
```
