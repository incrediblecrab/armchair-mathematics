```python
import ctypes as ct
import subprocess
import tempfile
import time
from pathlib import Path
from math import gcd, prod
from fractions import Fraction
from collections import Counter
import numpy as np
from scipy.sparse import coo_matrix, csr_matrix
from scipy.sparse.csgraph import connected_components

start = time.monotonic()
N, NH, n = 448345497600, 251596800, 1782
mul = np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]])
sh = 2*np.arange(6)
V = (np.arange(4096)[:,None] >> sh) & 3
first = V[np.arange(4096),np.argmax(V!=0,axis=1)]
normal = (mul[V,np.array([0,1,3,2])[first,None]] << sh).sum(axis=1)
pts = np.flatnonzero((normal==np.arange(4096)) & (normal!=0))
idx = np.full(4096,-1)
idx[pts] = np.arange(1365)
P = V[pts]
gens = []
for k in range(5):
    Q = P.copy()
    if k==0:
        Q = Q[:,[2,0,1,5,3,4]]
    elif k in (1,2):
        Q[:,0] ^= mul[k,P[:,1]]
        Q[:,4] ^= mul[k,P[:,3]]
    elif k==3:
        Q[:,0] ^= P[:,3]
        Q[:,5] ^= P[:,1]
        Q[:,4] ^= P[:,2]
    else:
        Q = Q[:,[3,4,5,0,1,2]]
    gens.append(idx[normal[(Q<<sh).sum(axis=1)]])

def sets(seed,gs):
    seed = tuple(sorted(seed))
    objs, pos = [seed], {seed:0}
    for o in objs:
        a = np.array(o)
        for g in gs:
            b = tuple(np.sort(g[a]).tolist())
            if b not in pos:
                pos[b] = len(objs)
                objs.append(b)
        assert len(objs)<=1365
    return objs,pos

def induce(objs,pos,g):
    return np.array([pos[tuple(np.sort(g[list(s)]).tolist())] for s in objs])

lines,li = sets([idx[normal[1^(t<<8)]] for t in range(4)]+[idx[1<<8]],gens)
lg = [induce(lines,li,g) for g in gens]
def words(gs):
    out = []
    for w,e in [('1214310040002123130303113034040304414411144011143121424142020001',5),
                ('1342144201421140324242434014112010321024230243111022133022444103',1)]:
        h = np.arange(len(gs[0]))
        for s in w*e:
            h = gs[int(s)][h]
        out.append(h)
    return out

def orbits(gs):
    z = len(gs[0])
    graph = coo_matrix((np.ones(z*len(gs)),(np.tile(np.arange(z),len(gs)),np.concatenate(gs))),
                       shape=(z,z))
    _,lab = connected_components(graph,directed=False)
    return [np.flatnonzero(lab==i) for i in range(max(lab)+1)]

K = words(lg)
blocks,bi = sets(next(o for o in orbits(K) if len(o)==315),lg)
assert len(blocks)==416
bg = [induce(blocks,bi,g) for g in lg]
near = next(o for o in orbits(words(bg)) if len(o)==100)
A = np.zeros((n,n),dtype=np.uint8)
A[0,1:417] = A[1:417,0] = 1
q,seen = [0],{0}
A[1,near+1] = 1
for i in q:
    for s in bg:
        j = s[i]
        if j not in seen:
            seen.add(j)
            q.append(j)
            A[j+1,1+s[np.flatnonzero(A[i+1,1:417])]] = 1
A[(1+np.arange(416))[:,None],417+np.array(blocks)] = 1
A[417:,1:417] = A[1:417,417:].T
inc = coo_matrix((np.ones(6825,dtype=np.int16),
                  (np.repeat(np.arange(1365),5),np.array(lines).ravel())),shape=(1365,1365)).tocsr()
col = (inc@inc.T).tocsr()
col.setdiag(0)
col.eliminate_zeros()
BB = ((col@col).toarray()>0) & (col.toarray()==0)
np.fill_diagonal(BB,False)
A[417:,417:] = BB
M = csr_matrix(A.astype(np.int16))
assert np.array_equal(A,A.T) and np.all((M@M).toarray()==96+4*A+320*np.eye(n,dtype=int))
H = [np.r_[0,1+b,417+k].astype(np.uint16) for b,k in zip(bg,lg)]
I = np.arange(n,dtype=np.uint16)
K = words(H)

def tree(x,gs):
    seen = {int(x)}
    q,edges = [int(x)],[]
    for u in q:
        for i,g in enumerate(gs):
            v = int(g[u])
            if v not in seen:
                seen.add(v)
                q.append(v)
                edges.append((u,v,i))
    return np.array(q,dtype=np.uint16),edges

os = [tree(min(o),K) for o in orbits(K)]
opts = []
for j,(o,edges) in enumerate(os):
    options = []
    pos = np.full(n,-1,dtype=int)
    pos[o] = np.arange(len(o))
    for k,(t,_) in enumerate(os):
        if len(t)!=len(o) or (j<2 and k!=1-j):
            continue
        tests = np.empty((len(o),len(t)),dtype=np.uint16)
        tests[0] = t
        for u,v,i in edges:
            tests[pos[v]] = K[i][tests[pos[u]]]
        good = np.ones(len(t),dtype=bool)
        for g in K:
            good &= (tests[pos[g[o]]]==g[tests]).all(axis=0)
        options.extend((k,tests[:,a].copy()) for a in np.flatnonzero(good))
    opts.append(options)

def extend(j,used,s):
    if j==len(os):
        return s.copy()
    o = os[j][0]
    for k,img in opts[j]:
        if k not in used:
            s[o] = img
            if all(np.array_equal(A[np.ix_(o,t)],A[np.ix_(img,s[t])]) for t,_ in os[:j+1]):
                r = extend(j+1,used|{k},s)
                if r is not None:
                    return r
    return None

s = extend(0,set(),I.copy())
print("Graph verified. Edge-subgroup orbit lengths/options:",[(len(o),len(u)) for (o,_),u in zip(os,opts)],
      "edge exchange:",s is not None,flush=True)
rng = np.random.default_rng(32589)
def transversal(b,gs):
    o,edges = tree(b,gs)
    pos = np.full(n,-1,dtype=int)
    pos[o] = np.arange(len(o))
    t = np.empty((len(o),n),dtype=np.uint16)
    t[0] = I
    for u,v,i in edges:
        t[pos[v]] = gs[i][t[pos[u]]]
    return o,pos,t

def hchain():
    size,gs,base,ts = NH,H,[],[]
    while size>1:
        moved = np.flatnonzero(np.any(np.array(gs)!=I,axis=0))
        if not len(moved):
            return
        b = int(moved[0])
        o,pos,t = transversal(b,gs)
        if size%len(o):
            return
        size //= len(o)
        base.append(b)
        ts.append(t)
        if size==1:
            return base,ts
        inv = np.argsort(t,axis=1).astype(np.uint16)
        new,distinct = [],set()
        for _ in range(2000):
            a = int(rng.integers(len(o)))
            g = gs[int(rng.integers(len(gs)))]
            h = inv[pos[g[o[a]]]][g[t[a]]]
            if not np.array_equal(h,I) and h.tobytes() not in distinct:
                distinct.add(h.tobytes())
                new.append(h)
                if len(new)>=30 or len(new)==size-1:
                    break
        gs = new
for attempt in range(20):
    ch = hchain()
    if ch is not None:
        break
assert ch is not None
hb,ht = ch
assert prod(map(len,ht))==NH
gb,gt = [],[]
if s is not None:
    assert np.array_equal(A,A[np.ix_(s,s)]) and s[0]==1
    si = np.argsort(s).astype(np.uint16)
    G = H + [si[g[s]] for g in H]
    o,_,t = transversal(0,G)
    assert len(o)==1782
    gb,gt = [0]+hb,[t]+ht
print("Base lengths:",gb or hb,list(map(len,gt or ht)),flush=True)

# Search the exact transversal product. Vertex colours only prune necessary
# conditions: a successful leaf must commute (or intertwine) on every vertex.
cpp = r'''
#include <cstdint>
#include <vector>
#include <algorithm>
#include <cstring>
using namespace std;
using P=uint16_t; using U=uint64_t;
const int n=1782;
int L,*B,*O; P*T; uint8_t*A;
vector<int> nb[n];
P *p,*q; U ca[n],cb[n]; const P* path[24];
vector<int> src[24],dst[24]; P witness[n];
U mix(U a){a^=a>>30;a*=0xbf58476d1ce4e5b9ULL;a^=a>>27;a*=0x94d049bb133111ebULL;return a^(a>>31);}
extern "C" void init(uint8_t*a,int l,int*b,int*o,P*t){
 A=a;L=l;B=b;O=o;T=t;
 for(int i=0;i<n;i++){nb[i].clear();for(int j=0;j<n;j++)if(A[i*n+j])nb[i].push_back(j);}
}
void color(P*g,U*c,int start){
 for(int i=0;i<n;i++){
   U z=1;int j=i;
   do{z=z*3+1+A[i*n+j];j=g[j];}while(j!=i);
   c[i]=mix(z);
 }
 for(int i=0;i<start;i++){
   int u=B[i],k=0;
   do{c[u]+=mix(937ULL*(i+1)+k++);u=g[u];}while(u!=B[i]);
 }
 U tmp[n];
 for(int r=0;r<3;r++){
   for(int i=0;i<n;i++){
     U z=0;for(int j:nb[i])z+=c[j];
     tmp[i]=mix(c[i]*101+c[g[i]]*313+z);
   }
   memcpy(c,tmp,sizeof(tmp));
 }
}
void setup(P*a,P*b,int start){
 p=a;q=b;color(p,ca,start);
 if(p==q)memcpy(cb,ca,sizeof(ca));else color(q,cb,start);
 for(int i=0;i<L;i++){
   int u=B[i];src[i].clear();
   do{src[i].push_back(u);u=p[u];}while(u!=B[i]);
 }
}
int apply(int x,int last){for(int j=last;j>=0;j--)x=path[j][x];return x;}
bool consistent(int i,int y){
 int x=B[i]; if(ca[x]!=cb[y])return false;
 for(int j=0;j<i;j++)for(int k=0;k<(int)src[j].size();k++){
   int u=src[j][k],v=dst[j][k];
   if((x==u)!=(y==v)||A[x*n+u]!=A[y*n+v])return false;
 }
 dst[i].clear();int v=y;
 do{dst[i].push_back(v);v=q[v];}while(v!=y);
 return dst[i].size()==src[i].size();
}
bool search(int i){
 if(i==L){
   for(int x=0;x<n;x++)if(apply(p[x],L-1)!=q[apply(x,L-1)])return false;
   for(int x=0;x<n;x++)witness[x]=apply(x,L-1);
   return true;
 }
 for(int a=O[i];a<O[i+1];a++){
   path[i]=T+a*n;int y=apply(path[i][B[i]],i-1);
   if(consistent(i,y)&&search(i+1))return true;
 }
 return false;
}
extern "C" int conj(P*a,P*b){
 setup(a,b,0);
 U x[n],y[n];memcpy(x,ca,sizeof(x));memcpy(y,cb,sizeof(y));
 sort(x,x+n);sort(y,y+n);
 if(!equal(x,x+n,y))return 0;
 return search(0);
}
extern "C" U central(P*a){
 U c=1; vector<vector<P>> gs;
 for(int i=L-1;i>=0;i--){
   setup(a,a,i);
   for(int j=0;j<i;j++){path[j]=T+O[j]*n;dst[j]=src[j];}
   vector<char> seen(n,false);seen[B[i]]=true; int m=1;
   for(int k=O[i]+1;k<O[i+1];k++){
     path[i]=T+k*n;int y=path[i][B[i]];
     if(seen[y]||!consistent(i,y)||!search(i+1))continue;
     gs.emplace_back(witness,witness+n);
     vector<int> que(1,B[i]); fill(seen.begin(),seen.end(),false);seen[B[i]]=true;
     for(size_t h=0;h<que.size();h++)for(auto&g:gs){
       int z=g[que[h]];if(!seen[z]){seen[z]=true;que.push_back(z);}
     }
     m=que.size();
   }
   c*=m;
 }
 return c;
}
'''
folder = tempfile.TemporaryDirectory()
root = Path(folder.name)
(root/"calc.cpp").write_text(cpp)
subprocess.run(["c++","-O3","-std=c++17","-shared","-fPIC",str(root/"calc.cpp"),
                "-o",str(root/"calc.so")],check=True)
lib = ct.CDLL(str(root/"calc.so"))
ptr = ct.c_void_p
lib.init.argtypes = [ptr,ct.c_int,ptr,ptr,ptr]
lib.central.argtypes = [ptr]
lib.central.restype = ct.c_uint64
lib.conj.argtypes = [ptr,ptr]
lib.conj.restype = ct.c_int

def calc(base,ts,total,kind):
    B = np.array(base,dtype=np.int32)
    O = np.array(np.cumsum([0]+list(map(len,ts))),dtype=np.int32)
    T = np.concatenate(ts)
    lib.init(A.ctypes.data,len(base),B.ctypes.data,O.ctypes.data,T.ctypes.data)
    reps,rows = {},[]
    mass = moment1 = moment2 = 0
    def insert(p,L,F,X):
        nonlocal mass,moment1,moment2
        f,a = int(F[0]),int(X[0])
        key = (L,tuple(F),tuple(X))
        bucket = reps.setdefault(key,[])
        if any(lib.conj(p.ctypes.data,h.ctypes.data) for h in bucket):
            return
        c = lib.central(p.ctypes.data) if L!=1 else total
        assert c>=L and total%c==0,(L,c)
        size = total//c
        bucket.append(p.copy())
        chi = (a+16*f-432)//36
        assert (a+16*f-432)%36==0
        row = (L,c,size,f,chi,f-1-chi)
        rows.append(row)
        mass += size
        moment1 += size*f
        moment2 += size*f*f
        assert mass<=total,(mass,total,row)
        print(kind,len(rows),"order,centralizer,size,fix,chi780,chi1001",*row,
              "uncovered",total-mass,"sec",round(time.monotonic()-start,1),flush=True)

    # Deduplicate samples using cheap traces first; increase the per-key cap
    # only if the exact sum of class sizes has not yet reached the group order.
    seen = Counter()
    for step in range(14000):
        if mass==total:
            break
        p = I
        skip = (0,0,0,1,0,2,1,3)[step%8]
        for t in reversed(ts[min(skip,len(ts)):]):
            p = t[int(rng.integers(len(t)))][p]
        pw = [I]
        h = p
        while not np.array_equal(h,I):
            pw.append(h)
            h = p[h]
            assert len(pw)<=64
        m = len(pw)
        fs = [int((v==I).sum()) for v in pw]
        aa = [int(A[I,v].sum()) for v in pw]
        for k in range(m):
            L = m//gcd(k,m)
            js = [(k*j)%m for j in range(1,L+1)]
            F = tuple(fs[j] for j in js)
            X = tuple(aa[j] for j in js)
            key = L,F,X
            seen[key] += 1
            if seen[key]<=5 or seen[key] in (8,13,21,34,55) or (step>600 and seen[key]%100==0):
                insert(pw[k],L,F,X)
        if step in (250,1000,4000):
            print(kind,"samples",step+1,"missing mass",total-mass,flush=True)
        if time.monotonic()-start>265:
            break
    print(kind,"sum,m1,m2",mass,moment1,moment2,flush=True)
    if kind=="G":
        d = sum(z[2] for z in rows if z[3]==0)
        print("G exact certified derangement lower bound:",d,Fraction(d,N),325*d-89*N,flush=True)
        if moment1==N:
            D = N-sum(z[2] for z in rows if z[3]>0)
            assert moment2==3*N
            print("G EXACT D,delta,sign:",D,Fraction(D,N),325*D-89*N,flush=True)
    elif mass==NH:
        assert moment1==3*NH
        nonzero = sum(Fraction(sz,f*NH) for _,_,sz,f,_,_ in rows)
        delta = 1-nonzero
        print("H EXACT D,delta,sign:",delta*N,delta,(325*delta-89)*N,flush=True)
    return mass==total

if gt:
    complete = calc(gb,gt,N,"G")
if not gt or (time.monotonic()-start<180):
    calc(hb,ht,NH,"H")
folder.cleanup()
```
