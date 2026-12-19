```python
import ctypes as ct
import subprocess
import tempfile
import time
from pathlib import Path
from math import gcd, prod
from fractions import Fraction
from collections import Counter, defaultdict
import numpy as np
from scipy.sparse import coo_matrix, csr_matrix
from scipy.sparse.csgraph import connected_components

start = time.monotonic()
def sec():
    return round(time.monotonic()-start, 2)

N, NH, n = 448345497600, 251596800, 1782
I = np.arange(n, dtype=np.uint16)
rng = np.random.default_rng(32589)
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
assert all(np.array_equal(A,A[np.ix_(h,h)]) for h in H)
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
assert s is not None and s[0]==1 and np.array_equal(A,A[np.ix_(s,s)])
si = np.argsort(s).astype(np.uint16)
G = H + [si[g[s]] for g in H]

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
    size,gs,base,ts,levels = NH,H,[],[],[]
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
        levels.append(gs)
        if size==1:
            return base,ts,levels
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
hb,ht,hl = ch
o,_,t = transversal(0,G)
assert len(o)==n
gb,gt,gl = [0]+hb,[t]+ht,[G]+hl
assert prod(map(len,gt))==N and prod(map(len,ht))==NH
print("Verified graph; base, transversal lengths:",gb,list(map(len,gt)),sec(),flush=True)

cpp = r'''
#include <cstdint>
#include <vector>
#include <algorithm>
#include <cstring>
#include <chrono>
using namespace std;
using P=uint16_t; using U=uint64_t;
const int n=1782;
int L,*B,*O; P*T; uint8_t*A;
vector<int> nb[n]; vector<P> invtab; int pos[12][n];
P *p,*q; U ca[n],cb[n]; const P* path[12];
vector<int> src[12],dst[12]; P witness[n];
vector<vector<P>> found;
U iterations;
chrono::steady_clock::time_point deadline;
void budget(double seconds){iterations=0;deadline=chrono::steady_clock::now()+chrono::milliseconds(int(1000*seconds));}
void tick(){if((++iterations&65535)==0 && chrono::steady_clock::now()>deadline)throw 1;}
U mix(U a){a^=a>>30;a*=0xbf58476d1ce4e5b9ULL;a^=a>>27;a*=0x94d049bb133111ebULL;return a^(a>>31);}
extern "C" void init(uint8_t*a,int l,int*b,int*o,P*t){
 A=a;L=l;B=b;O=o;T=t;
 for(int i=0;i<n;i++){nb[i].clear();for(int j=0;j<n;j++)if(A[i*n+j])nb[i].push_back(j);}
 invtab.resize(O[L]*n);memset(pos,-1,sizeof(pos));
 for(int i=0;i<L;i++)for(int k=O[i];k<O[i+1];k++){
   const P*u=T+k*n;P*v=invtab.data()+k*n;
   pos[i][u[B[i]]]=k;for(int x=0;x<n;x++)v[u[x]]=x;
 }
}
extern "C" int schreier(int i,int ng,P*sg){
 P w[n];
 for(int j=0;j<ng;j++)for(int k=O[i];k<O[i+1];k++){
   P*g=sg+j*n,*t=T+k*n;
   for(int x=0;x<n;x++)w[x]=g[t[x]];
   for(int h=i;h<L;h++){
     int a=pos[h][w[B[h]]];if(a<0)return 0;
     if(a!=O[h]){const P*v=invtab.data()+a*n;for(int x=0;x<n;x++)w[x]=v[w[x]];}
   }
   for(int x=0;x<n;x++)if(w[x]!=x)return 0;
 }
 return 1;
}
void color(P*g,U*c,int start){
 for(int i=0;i<n;i++){
   U z=1;int j=i;
   do{z=z*3+1+A[i*n+j];j=g[j];}while(j!=i);
   c[i]=mix(z);
 }
 if(B[0]!=0)c[0]+=mix(123456);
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
int mappt(int x,int last){for(int j=last;j>=0;j--)x=path[j][x];return x;}
bool consistent(int i,int y){
 int x=B[i];if(ca[x]!=cb[y])return false;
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
   for(int x=0;x<n;x++)if(mappt(p[x],L-1)!=q[mappt(x,L-1)])return false;
   for(int x=0;x<n;x++)witness[x]=mappt(x,L-1);
   return true;
 }
 for(int a=O[i];a<O[i+1];a++){
   tick();path[i]=T+a*n;int y=mappt(path[i][B[i]],i-1);
   if(consistent(i,y)&&search(i+1))return true;
 }
 return false;
}
extern "C" int equiv(P*a,P*b,double secs){
 budget(secs);setup(a,b,0);
 U x[n],y[n];memcpy(x,ca,sizeof(x));memcpy(y,cb,sizeof(y));
 sort(x,x+n);sort(y,y+n);
 if(!equal(x,x+n,y))return 0;
 try{return search(0);}catch(int){return -1;}
}
extern "C" U central(P*a,double secs){
 budget(secs);U c=1;found.clear();
 try{
 for(int i=L-1;i>=0;i--){
   setup(a,a,i);
   for(int j=0;j<i;j++){path[j]=T+O[j]*n;dst[j]=src[j];}
   vector<char> seen(n,false);seen[B[i]]=true; int m=1;
   for(int k=O[i]+1;k<O[i+1];k++){
     path[i]=T+k*n;int y=path[i][B[i]];
     if(seen[y]||!consistent(i,y)||!search(i+1))continue;
     found.emplace_back(witness,witness+n);
     vector<int> que(1,B[i]); fill(seen.begin(),seen.end(),false);seen[B[i]]=true;
     for(size_t h=0;h<que.size();h++)for(auto&g:found){
       int z=g[que[h]];if(!seen[z]){seen[z]=true;que.push_back(z);}
     }
     m=que.size();
   }
   c*=m;
 }
 }catch(int){return 0;}
 return c;
}
extern "C" int ngen(){return int(found.size());}
extern "C" void getgens(P*out){for(auto&g:found){memcpy(out,g.data(),n*sizeof(P));out+=n;}}
'''
folder = tempfile.TemporaryDirectory()
root = Path(folder.name)
(root/"calc.cpp").write_text(cpp)
subprocess.run(["c++","-O3","-std=c++14","-shared","-fPIC",str(root/"calc.cpp"),
                "-o",str(root/"calc.so")],check=True)
lib = ct.CDLL(str(root/"calc.so"))
ptr = ct.c_void_p
lib.init.argtypes = [ptr,ct.c_int,ptr,ptr,ptr]
lib.schreier.argtypes = [ct.c_int,ct.c_int,ptr]
lib.central.argtypes = [ptr,ct.c_double]
lib.central.restype = ct.c_uint64
lib.equiv.argtypes = [ptr,ptr,ct.c_double]
lib.getgens.argtypes = [ptr]

def activate(base,ts,levels):
    B = np.array(base,dtype=np.int32)
    O = np.array(np.cumsum([0]+list(map(len,ts))),dtype=np.int32)
    T = np.concatenate(ts)
    lib.init(A.ctypes.data,len(base),B.ctypes.data,O.ctypes.data,T.ctypes.data)
    for i,gs in enumerate(levels):
        v = np.ascontiguousarray(gs,dtype=np.uint16)
        assert lib.schreier(i,len(v),v.ctypes.data), ("Schreier failure",i)
    print("All Schreier generators sifted to identity; exact order",prod(map(len,ts)),sec(),flush=True)
    return B,O,T

def collect(kind,ts,total,target,zero_only,until):
    buckets = defaultdict(list)
    rows,centralizers = [],[]
    atoms = Counter()
    seen_mass = 0
    reciprocal = Fraction(0)
    def admit(p,key,m,f,a,recipe):
        nonlocal seen_mass,reciprocal
        for j in buckets[key]:
            if np.array_equal(p,rows[j][0]):
                return
            eq = lib.equiv(p.ctypes.data,rows[j][0].ctypes.data,2.0)
            if eq!=0:  # inconclusive comparisons never certify a new class
                return
        c = lib.central(p.ctypes.data,4.0) if m!=1 else total
        if not c:
            return
        assert c>=m and total%c==0,(m,c)
        if m!=1 and c>m:
            gs = np.empty((lib.ngen(),n),dtype=np.uint16)
            lib.getgens(gs.ctypes.data)
            if len(gs):
                centralizers.append((gs,p.copy()))
        sz = total//c
        chi,rem = divmod(a+16*f-432,36)
        assert rem==0
        j = len(rows)
        buckets[key].append(j)
        rows.append((p.copy(),m,c,sz,f,chi,f-1-chi))
        seen_mass += sz
        assert seen_mass<=target,(kind,m,c,seen_mass,target)
        if kind=="H":
            reciprocal += Fraction(sz,NH*f)
        print(kind,j+1,"order c size fix chi780 chi1001:",m,c,sz,f,chi,f-1-chi,
              "unaccounted",target-seen_mass,"sec",sec(),
              ("rep "+str(recipe)) if f==0 else "",flush=True)

    for step in range(100000):
        if seen_mass==target or sec()>until:
            break
        if step>100 and step%4==0 and centralizers:
            j = int(rng.integers(len(centralizers)))
            gs,anchor = centralizers[j]
            word = rng.integers(len(gs),size=24)
            p = anchor
            for i in word:
                p = gs[i][p]
            recipe = ("centralizer",j,word.tolist())
        else:
            skip = (0,0,0,1,0,2,1,3)[step%8] if kind=="H" or not zero_only else 0
            inds = [0 if j<skip else int(rng.integers(len(t))) for j,t in enumerate(ts)]
            p = I
            for t,i in reversed(list(zip(ts,inds))):
                p = t[i][p]
            recipe = inds
        if zero_only and np.any(p==I):
            continue
        pw = [I]
        h = p
        while not np.array_equal(h,I):
            pw.append(h)
            h = p[h]
            assert len(pw)<=64
        m = len(pw)
        fs = [int(np.count_nonzero(v==I)) for v in pw]
        aa = [int(A[I,v].sum()) for v in pw]
        local = [int(np.count_nonzero(v[1:417]==I[1:417])) for v in pw] if kind=="H" else [0]*m
        for k in range(m):
            if zero_only and fs[k]:
                continue
            L = m//gcd(k,m)
            js = [(k*j)%m for j in range(1,L+1)]
            key = (L,tuple((fs[j],aa[j],local[j]) for j in js))
            atoms[key] += 1
            if atoms[key]<=5 or atoms[key] in (8,13,21,34,55) or (step>400 and atoms[key]%131==0):
                admit(pw[k],key,L,fs[k],aa[k],(recipe,k))
        if step in (250,1000,4000,16000):
            print(kind,"samples",step+1,"unaccounted",target-seen_mass,sec(),flush=True)
    if kind=="H":
        lo = 1-reciprocal-Fraction(NH-seen_mass,NH)
        hi = 1-reciprocal-Fraction(NH-seen_mass,NH*n)
        print("H exact delta interval",lo,hi,"lower sign",(325*lo-89)*N,flush=True)
        if seen_mass==NH:
            assert sum(r[3]*r[4] for r in rows)==3*NH
            print("H COMPLETE: D delta sign",lo*N,lo,(325*lo-89)*N,flush=True)
    else:
        d = sum(r[3] for r in rows if not r[4])
        print("G certified zero mass D >=",d,"delta >=",Fraction(d,N),"sign >=",325*d-89*N,flush=True)
    return rows,seen_mass

keep = activate(hb,ht,hl)
hr,hm = collect("H",ht,NH,NH,False,85)
keep = activate(gb,gt,gl)
if hm==NH:
    # Each positive G class meets H. Fuse the explicitly constructed H
    # representatives by testing conjugacy in the certified G chain.
    by = defaultdict(list)
    for p,m,c,sz,f,x,y in hr:
        bucket = by[m,f,x,y]
        for j,(u,hsize) in enumerate(bucket):
            e = lib.equiv(p.ctypes.data,u.ctypes.data,10.0)
            assert e!=-1, ("inconclusive fusion",m,f)
            if e:
                bucket[j] = (u,hsize+sz)
                break
        else:
            bucket.append((p,sz))
    pos = []
    for (m,f,x,y),bucket in by.items():
        for u,hsize in bucket:
            sz,rem = divmod(n*hsize,f)
            assert rem==0 and N%sz==0
            pos.append((u,m,N//sz,sz,f,x,y))
    D = N-sum(r[3] for r in pos)
    m1 = sum(r[3]*r[4] for r in pos)
    m2 = sum(r[3]*r[4]**2 for r in pos)
    assert (m1,m2)==(N,3*N)
    print("G positive rows (order,c,size,fix,chi780,chi1001):",
          sorted(r[1:] for r in pos),flush=True)
    print("G exact moments",m1,m2,"exact D,delta,325D-89N",D,Fraction(D,N),325*D-89*N,sec(),flush=True)
    zr,zm = collect("Gzero",gt,N,D,True,276)
    allrows = pos+zr
    complete = zm==D
else:
    allrows,gm = collect("G",gt,N,N,False,277)
    complete = gm==N

if complete:
    print("COMPLETE zero-class multiset (order, centralizer, class size, chi780, chi1001):",
          sorted((m,c,z,x,y) for _,m,c,z,f,x,y in allrows if not f),flush=True)
    def inner(i,j):
        return sum(r[3]*(1 if i==0 else r[i])*(1 if j==0 else r[j]) for r in allrows)
    assert all(inner(i,j)==(N if i==j else 0) for i in (0,5,6) for j in (0,5,6))
    d = sum(r[3] for r in allrows if not r[4])
    print("Class count, orthogonality, D, delta, sign:",len(allrows),"passed",
          d,Fraction(d,N),325*d-89*N,sec(),flush=True)
folder.cleanup()
```
