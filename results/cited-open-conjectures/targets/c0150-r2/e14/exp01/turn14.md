```python
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from functools import cache
from hashlib import sha256
from math import comb, prod
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import ctypes as C
import shutil
import subprocess
import numpy as np

start = monotonic()
FIRST = 483
P, M, H = 998244353, 1021, 65521
U = np.uint64
params = ((3,M,(421,593,39,817,159)), (7,H,(3911,681,503,17011,27827)))
W = [[0]+[pow(1-pow(q,j,P),-1,P) for j in range(1,33)] for q in (3,9)]
den = tuple(prod(1-pow(q,j,P) for j in range(1,33)) % P for q in (3,9))
assert den == (351839196,497497185) and 16*P**2 < 2**64

@cache
def children(word):
    depth = v = 0
    kids = []
    for c in bin(word)[3:-1]:
        v = 2*v+int(c)
        depth += 1 if c=="1" else -1
        if not depth:
            kids.append(v)
            v = 0
    assert depth == 0
    return tuple(kids)

def functional(a,h):
    _,p,weights = params[h]
    a = list(a)+[0]*(6-len(a))
    d = [0]
    for j in range(1,6):
        d.append((j*a[j]-sum(d[i]*a[j-i] for i in range(1,j)))%p)
    return sum(x*y for x,y in zip(d[1:],weights))%p

@cache
def small(word,h):
    q,p,_ = params[h]
    def mul(a,b):
        z = [0]*min(6,len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b[:len(z)-i]):
                z[i+j] = (z[i+j]+x*y)%p
        return z
    n = word.bit_length()//2
    assert n<=5
    f,b = [0,1],[1]
    for k in children(word):
        g,s,c,_ = small(k,h)
        f = mul(f,[s]+[-x for x in g[1:]])
        b = mul(b,c)
    s = sum(x*pow(1-pow(q,j,p),-1,p) for j,x in enumerate(f) if j)%p
    whole = b+[0]*(n+1-len(b))
    whole[n] = (whole[n]+s)%p
    return f,s,whole,(functional(whole,h)-functional(b,h))%p

R = [0,1,1,2,4,9,20,48,115,286,719,1842,4766,12486,32973,87811]
def roots():
    code = [None,np.array([2],dtype=U)]
    last = [None,np.zeros(1,dtype=np.int8)]
    idx = [None,np.zeros(1,dtype=np.int32)]
    cor = [None,np.array([[small(2,h)[3] for h in range(2)]],dtype=np.int32)]
    sg = [None,cor[1].copy()]
    F = [[None,np.ones((1,1),dtype=np.uint32)] for w in W]
    S = [[None,np.array([w[1]],dtype=np.uint32)] for w in W]
    for n in range(2,16):
        code.append(np.empty(R[n],dtype=U))
        last.append(np.empty(R[n],dtype=np.int8))
        idx.append(np.empty(R[n],dtype=np.int32))
        sg.append(np.empty((R[n],2),dtype=np.int32))
        for f in F:
            f.append(np.empty((R[n],n),dtype=np.uint32))
        pos = 0
        for k in range(1,n):
            t = n-k
            e = np.flatnonzero(last[t]<=k)
            lo = np.where(last[t][e]==k,idx[t][e],0)
            m = R[k]-lo.astype(np.int64)
            ii = np.repeat(e,m)
            jj = np.arange(len(ii))-np.repeat(np.cumsum(m)-m-lo,m)
            for o in range(0,len(ii),4096):
                i,j = ii[o:o+4096],jj[o:o+4096]
                sl = slice(pos,pos+len(i))
                code[n][sl] = (((code[t][i]>>1)<<(2*k))|code[k][j])<<1
                last[n][sl],idx[n][sl] = k,j
                sg[n][sl] = sg[t][i]+sg[k][j]-(cor[t][i] if t<=5 else 0)
                for f,s in zip(F,S):
                    x = f[t][i].astype(U)
                    a = np.column_stack((s[k][j],P-f[k][j])).astype(U)
                    y = np.zeros((len(i),n),dtype=U)
                    for d in range(t):
                        y[:,d:d+k+1] += x[:,d,None]*a
                    f[n][sl] = y%P
                pos += len(i)
        assert pos==R[n]==np.unique(code[n]).size
        if n<=5:
            cor.append(np.array([[small(int(v),h)[3] for h in range(2)]
                                 for v in code[n]],dtype=np.int32))
            sg[n] += cor[n]
        sg[n] %= np.array([M,H],dtype=np.int32)
        for f,s,w in zip(F,S,W):
            s.append((f[n].astype(U)@np.array(w[1:n+1],dtype=U)%P).astype(np.uint32))
    return code,sg,F,S

code,sg,F,S = roots()

# Independent check of the actual sharding invariant. Enumerate deleted
# vertex sets by leaf peeling, then evaluate the induced forest by edge
# inclusion-exclusion, without using rooted pruning polynomials.
def audit_shard():
    limbs = [(k,R[k]//2) for k in (15,11,5)]
    enc = tuple(int(code[k][i]) for k,i in limbs)
    adj = [0]
    def add(parent,word):
        i = len(adj)
        adj[parent] |= 1<<i
        adj.append(1<<parent)
        for k in children(word):
            add(i,k)
    for k in enc:
        add(0,k)
    assert len(adj)==32
    @cache
    def ie(n,edges):
        ans = [0,0]
        for mask in range(1<<len(edges)):
            labels = list(range(n))
            for j,(a,b) in enumerate(edges):
                if mask>>j&1:
                    x,y = labels[a],labels[b]
                    labels = [x if v==y else v for v in labels]
            parts = Counter(labels).values()
            for h,(q,p,_) in enumerate(params):
                ans[h] += (-1)**mask.bit_count()*prod(pow(1-pow(q,v,p),-1,p) for v in parts)
        return tuple(v%p for v,(_,p,_) in zip(ans,params))
    polys = [[1],[1]]
    level = {0}
    ns = []
    for r in range(1,6):
        level = {mask|(1<<i) for mask in level for i in range(32)
                 if not (mask>>i)&1 and (adj[i]&~mask).bit_count()==1}
        ns.append(len(level))
        c = [0,0]
        for mask in level:
            verts = [i for i in range(32) if mask>>i&1]
            edges = tuple((i,j) for i in range(r) for j in range(i)
                          if adj[verts[i]]>>verts[j]&1)
            v = ie(r,edges)
            for h in range(2):
                c[h] += v[h]
        for h,(_,p,_) in enumerate(params):
            polys[h].append(c[h]%p)
    direct = tuple(functional(a,h) for h,a in enumerate(polys))
    stored = tuple(sum(int(sg[k][i,h]) for k,i in limbs)%p
                   for h,(_,p,_) in enumerate(params))
    assert direct==stored
    print("independent pruning audit: U limbs",enc,"connected-complement counts",ns,
          "signature",direct,flush=True)
audit_shard()

der = np.zeros((32,M),dtype=np.int64)
for k in range(1,16):
    for j in range(1,31//k+1):
        der[k*j] += k*np.bincount((sg[k][:,0]*j)%M,minlength=M)
forests = np.zeros_like(der)
forests[0,0] = 1
for n in range(1,32):
    v = np.zeros(2*M-1,dtype=np.int64)
    for d in range(1,n+1):
        v += np.convolve(der[d],forests[n-d])
    v[:M-1] += v[M:]
    assert np.all(v[:M]%n==0)
    forests[n] = v[:M]//n
sizes = forests[31]
assert (int(sizes[:FIRST].sum()),int(sizes[FIRST:].sum())) == (38841288722,43428896228)
print("D32:",den,"U resume shard:",FIRST,"prefix and suffix:",int(sizes[:FIRST].sum()),
      int(sizes[FIRST:].sum()),flush=True)

def parts(n,k=1):
    if not n:
        yield ()
    for i in range(k,min(15,n)+1):
        for t in parts(n-i,i):
            yield (i,)+t

@cache
def count(pr):
    return prod(comb(R[k]+m-1,m) for k,m in Counter(pr).items())

@cache
def table(k,j):
    return np.array([comb(i,j) for i in range(R[k]+j-1)],dtype=np.int64)

def decode(part,ranks):
    rank = np.array(ranks,dtype=np.int64,copy=True)
    ids = []
    for k,m in Counter(part).items():
        radix = comb(R[k]+m-1,m)
        r = rank%radix
        rank //= radix
        if m==1:
            ids.append(r)
        else:
            group = []
            for j in range(m,0,-1):
                tab = table(k,j)
                v = np.searchsorted(tab,r,side="right")-1
                group.append(v-j+1)
                r = r-tab[v]
            ids.extend(reversed(group))
    assert not np.any(rank)
    return ids

plans = []
lm = defaultdict(set)
rhs = set()
for pr in parts(31):
    m = pr.count(1)
    r = pr[m:]
    a,b = min(((r[:i],r[i:]) for i in range(len(r)+1)),
              key=lambda ab:(max(map(count,ab)),count(ab[0])*count(ab[1]),
                             abs(sum(ab[0])-sum(ab[1]))))
    con = int(bool(a and b and a[-1]==b[0]))
    if sum(a)<sum(b):
        a,b,con = b,a,-con
    lm[a].add(m)
    rhs.add(b)
    plans.append((m,a,b,con))
sides = sorted(set(lm)|rhs)
sid = {a:i for i,a in enumerate(sides)}
rowoff = np.array([0]+list(np.cumsum([count(a) for a in sides])),dtype=np.int64)
leftoff,rightoff = {},{}
nw = 0
for a in sides:
    if a in rhs:
        rightoff[a] = nw
        nw += count(a)*(sum(a)+1)
    for m in sorted(lm[a]):
        leftoff[m,a] = nw
        nw += count(a)*(32-m-sum(a))
assert len(plans)==6158 and len(sides)==1008 and nw==182416949

@cache
def kernel(h,m,degree):
    w = W[h]
    d = 31-m-degree
    v = [sum((-1)**j*comb(m,j)*pow(w[1],m-j,P)*w[1+i+j]
             for j in range(m+1))%P for i in range(32-m)]
    return np.array([v[i:i+d+1] for i in range(degree+1)],dtype=U)

def exact(enc,w):
    bits = comb(w+31,31).bit_length()+1
    mask = (1<<((w+1)*bits))-1
    @cache
    def cond(kids):
        row = [1<<(c*bits) for c in range(w+1)]
        for t in kids:
            s,v = cond(children(t))
            row = [a*(s-b)&mask for a,b in zip(row,v)]
        return sum(row)&mask,row
    val = cond(enc)[0]
    cond.cache_clear()
    return [(val>>(bits*j))&((1<<bits)-1) for j in range(w+1)]

cpp = r'''
#include <algorithm>
#include <cstdint>
#include <tuple>
#include <vector>
using D=uint32_t;using V=uint64_t;using L=int64_t;
struct Group{int p,h,lo,hi;};
struct Plan{L a,b,p,h,con,d,left,right;};
struct Tile{int pid,ag,bg;D end;};
struct Hit{D v,w,p,i,j;};
constexpr D P=998244353;
template<int N> static D row(const D*l,const D*r,int n,D*out,int con,int bound,const int*right){
    D removed=0;
    for(int j=0;j<n;j++){
        V sum=0;for(int k=0;k<N;k++)sum+=V(l[k])*r[V(j)*N+k];
        bool bad=con==1?bound>right[j]:(con==-1&&bound<right[j]);
        out[j]=bad?~D(0):D(sum%P);removed+=bad;
    }
    return removed;
}
using Row=D(*)(const D*,const D*,int,D*,int,int,const int*);
static Row rows[]={nullptr,row<1>,row<2>,row<3>,row<4>,row<5>,row<6>,row<7>,row<8>,
                    row<9>,row<10>,row<11>,row<12>,row<13>,row<14>,row<15>,row<16>};
extern "C" int run(int sh,const Plan*plan,int np,const int*pr,const Group*gr,const L*off,
 const int*first,const int*last,const D*f3,const D*f9,V*stats,V*out,int cap){
    std::vector<std::vector<Tile>> bins(65521);
    for(int k=0;k<np;k++){
        const auto&t=plan[k];const int*x=pr+1022*t.a,*y=pr+1022*t.b;
        bool flip=x[1021]-x[0]>y[1021]-y[0];if(flip)std::swap(x,y);
        int target=sh-t.p;if(target<0)target+=1021;
        for(int i=x[0];i<x[1021];i++){
            int b=target-gr[i].p;if(b<0)b+=1021;
            for(int j=y[b];j<y[b+1];j++){
                int h=t.h+gr[i].h+gr[j].h;
                if(h>=65521)h-=65521;if(h>=65521)h-=65521;
                bins[h].push_back({k,flip?j:i,flip?i:j,0});
            }
        }
    }
    V trees=0,one=0,two=0,nb=0,mx=0;
    std::vector<D> values,table,repeat;std::vector<Hit> hits;
    for(int h=0;h<65521;h++){
        auto&t=bins[h];if(t.empty())continue;
        V raw=0;
        for(auto&z:t){
            auto a=gr[z.ag],b=gr[z.bg];
            raw+=V(a.hi-a.lo)*(b.hi-b.lo);if(raw>(1ull<<28))return 1;z.end=D(raw);
        }
        values.resize(raw);D pos=0,removed=0;
        for(auto z:t){
            const auto&p=plan[z.pid];auto a=gr[z.ag],b=gr[z.bg];
            int d=p.d,n=b.hi-b.lo,con=p.con;
            const int*lb=(con==-1?first:last)+off[p.a];
            const int*rb=(con==-1?last:first)+off[p.b]+b.lo;
            auto fn=rows[d];const D*r=f3+p.right+V(b.lo)*d;
            for(int i=a.lo;i<a.hi;i++,pos+=n)
                removed+=fn(f3+p.left+V(i)*d,r,n,values.data()+pos,con,lb[i],rb);
            if(pos!=z.end)return 2;
        }
        trees+=raw-removed;nb+=(raw>removed);mx=std::max<V>(mx,raw-removed);
        if(raw-removed<2)continue;
        D slots=1;while(slots<2*(raw-removed))slots*=2;
        table.assign(slots,~D(0));repeat.clear();
        for(D i=0;i<raw;i++){
            D v=values[i];if(v==~D(0))continue;
            D k=v&(slots-1);
            while(table[k]!=~D(0)&&(values[table[k]]&0x7fffffff)!=v)k=(k+1)&(slots-1);
            if(table[k]==~D(0)){table[k]=i;continue;}
            D orig=table[k];
            if(!(values[orig]>>31)){repeat.push_back(orig);values[orig]|=1u<<31;}
            repeat.push_back(i);
        }
        hits.clear();
        for(D i:repeat){
            auto it=std::upper_bound(t.begin(),t.end(),i,[](D x,const Tile&z){return x<z.end;});
            if(it==t.end())return 3;
            auto a=gr[it->ag],b=gr[it->bg];const auto&p=plan[it->pid];
            D ord=i-(it==t.begin()?0:(it-1)->end);
            D l=a.lo+ord/(b.hi-b.lo),r=b.lo+ord%(b.hi-b.lo);
            V s=0,s9=0;
            for(int j=0;j<p.d;j++){
                V il=p.left+V(l)*p.d+j,ir=p.right+V(r)*p.d+j;
                s+=V(f3[il])*f3[ir];s9+=V(f9[il])*f9[ir];
            }
            if(s%P!=(values[i]&0x7fffffff))return 4;
            hits.push_back({D(s%P),D(s9%P),D(it->pid),l,r});
        }
        std::sort(hits.begin(),hits.end(),[](auto a,auto b){return std::tie(a.v,a.w)<std::tie(b.v,b.w);});
        for(size_t i=0;i<hits.size();){
            size_t j=i+1;while(j<hits.size()&&hits[j].v==hits[i].v)j++;
            one+=V(j-i)*(j-i-1)/2;
            for(size_t k=i;k<j;){
                size_t l=k+1;while(l<j&&hits[l].w==hits[k].w)l++;
                for(size_t a=k;a<l;a++)for(size_t b=a+1;b<l;b++){
                    auto x=hits[a],y=hits[b];
                    if(two<V(cap)){
                        V*z=out+8*two;z[0]=h;z[1]=(V(x.v)<<32)|x.w;
                        z[2]=x.p;z[3]=x.i;z[4]=x.j;z[5]=y.p;z[6]=y.i;z[7]=y.j;
                    }
                    two++;
                }
                k=l;
            }
            i=j;
        }
    }
    stats[0]=trees;stats[1]=one;stats[2]=two;stats[3]=nb;stats[4]=mx;return 0;
}
'''

with TemporaryDirectory(prefix="ps32-u-",dir=".") as tmp:
    path = Path(tmp)
    assert 8*nw < shutil.disk_usage(path).free//8
    (path/"u.cpp").write_text(cpp,encoding="ascii")
    cc = shutil.which("c++") or shutil.which("g++")
    assert cc
    subprocess.run([cc,"-std=c++17","-O3","-march=native","-shared","-fPIC",
                    str(path/"u.cpp"),"-o",str(path/"u.so")],check=True)
    lib = C.CDLL(str((path/"u.so").resolve()))
    ptr = C.c_void_p
    lib.run.argtypes = [C.c_int,ptr,C.c_int]+[ptr]*9+[C.c_int]
    lib.run.restype = C.c_int
    fp = np.memmap(path/"factors",dtype=np.uint32,mode="w+",shape=(2,nw))
    ranks = np.empty(int(rowoff[-1]),dtype=np.int32)
    first,last = np.empty_like(ranks),np.empty_like(ranks)
    primary = np.empty((len(sides),M+1),dtype=np.int32)
    groups = []
    ng = 0
    for ai,a in enumerate(sides):
        n = count(a)
        degree = sum(a)
        raw = np.empty(n,dtype=np.int64)
        for o in range(0,n,8192):
            rr = np.arange(o,min(o+8192,n))
            sig = np.zeros((len(rr),2),dtype=np.int32)
            for k,j in zip(a,decode(a,rr)):
                sig += sg[k][j]
            raw[o:o+len(rr)] = (sig[:,0].astype(np.int64)%M)*H + sig[:,1]%H
        order = np.argsort(raw,kind="stable").astype(np.int32)
        raw = raw[order]
        lo = np.r_[0,np.flatnonzero(np.diff(raw))+1]
        g = np.column_stack((raw[lo]//H,raw[lo]%H,lo,np.r_[lo[1:],n])).astype(np.int32)
        primary[ai] = ng+np.searchsorted(g[:,0],np.arange(M+1))
        ng += len(g)
        groups.append(g)
        off = int(rowoff[ai])
        ranks[off:off+n] = order
        for o in range(0,n,4096):
            rr = order[o:o+4096]
            ids = decode(a,rr)
            sl = slice(off+o,off+o+len(rr))
            first[sl],last[sl] = (ids[0],ids[-1]) if ids else (0,0)
            for h,(f,s) in enumerate(zip(F,S)):
                x = np.ones((len(rr),1),dtype=U)
                for k,j in zip(a,ids):
                    hv = np.column_stack((s[k][j],P-f[k][j])).astype(U)
                    y = np.zeros((len(rr),x.shape[1]+k),dtype=U)
                    for l in range(k+1):
                        y[:,l:l+x.shape[1]] += hv[:,l,None]*x
                    x = y%P
                if a in rhs:
                    z = rightoff[a]+o*(degree+1)
                    fp[h,z:z+x.size] = x.ravel()
                for m in lm[a]:
                    K = kernel(h,m,degree)
                    d = K.shape[1]
                    assert d<=16
                    y = np.zeros((len(rr),d),dtype=U)
                    for l in range(0,degree+1,16):
                        y += (x[:,l:l+16]@K[l:l+16])%P
                    z = leftoff[m,a]+o*d
                    fp[h,z:z+y.size] = (y%P).ravel()
    groups = np.vstack(groups)
    plan = np.array([(sid[a],sid[b],m*int(sg[1][0,0])%M,m*int(sg[1][0,1])%H,
                      con,sum(b)+1,leftoff[m,a],rightoff[b])
                     for m,a,b,con in plans],dtype=np.int64)
    assert plan.shape==(6158,8) and len(groups)==1123195

    def encoding(pid,i,j):
        m,a,b,_ = plans[pid]
        ii = ranks[rowoff[sid[a]]+i]
        jj = ranks[rowoff[sid[b]]+j]
        ids = decode(a,[ii])+decode(b,[jj])
        return tuple(sorted((2,)*m+tuple(int(code[k][v[0]]) for k,v in zip(a+b,ids))))

    @cache
    def rooted(enc,h):
        x = [0,1]
        for k in enc:
            f,s = rooted(children(k),h)
            z = [s]+[-v for v in f[1:]]
            y = [0]*(len(x)+len(z)-1)
            for i,v in enumerate(x):
                for j,u in enumerate(z):
                    y[i+j] += v*u
            x = [v%P for v in y]
        return x,sum(v*w for v,w in zip(x,W[h]))%P

    for pid in range(2,len(plans),73):
        m,a,b,con = plans[pid]
        _,_,_,_,_,d,lo,ro = map(int,plan[pid])
        i,j = count(a)//3,count(b)//2
        enc = encoding(pid,i,j)
        for h in range(2):
            l = fp[h,lo+i*d:lo+(i+1)*d]
            r = fp[h,ro+j*d:ro+(j+1)*d]
            assert sum(int(x)*int(y) for x,y in zip(l,r))%P==rooted(enc,h)[1]

    def run(sh):
        cap = 4
        while True:
            out = np.empty((cap,8),dtype=U)
            st = np.empty(5,dtype=U)
            err = lib.run(sh,plan.ctypes.data,len(plans),*(v.ctypes.data for v in
                          (primary,groups,rowoff,first,last,fp[0],fp[1],st,out)),cap)
            assert not err,(sh,err)
            n,n1,n2,nfine,maxbin = map(int,st)
            assert n==int(sizes[sh]),(sh,n,sizes[sh])
            if n2<=cap:
                break
            cap = n2
        for h,key,p,i,j,r,k,l in out[:n2].tolist():
            A,B = encoding(p,i,j),encoding(r,k,l)
            assert A!=B and all(((rooted(v,0)[1]<<32)|rooted(v,1)[1])==key for v in (A,B))
            for w in (16,32,64,128,256,496):
                x,y = exact(A,w),exact(B,w)
                d = next((t for t in range(w+1) if x[t]!=y[t]),None)
                if d is not None:
                    print("DIFFERENT U",sh,h,divmod(key,1<<32),A,B,
                          "first weight,counts:",d,x[d],y[d],flush=True)
                    break
            else:
                for k in range(1,33):
                    for t in range(496,k-1,-1):
                        x[t]-=x[t-k]
                print("COUNTEREXAMPLE U",A,B,"D32*S ascending:",x,flush=True)
        return sh,n,n1,n2,nfine,maxbin

    total = ties1 = ties2 = fine = largest = 0
    end = FIRST
    perf = []
    digest = sha256()
    with ThreadPoolExecutor(max_workers=3) as pool:
        probe = list(pool.map(run,range(246,249)))
        assert tuple(sum(v[i] for v in probe) for i in (1,2,3))==(253319734,291952,0)
        print("verified previous shard overlap; continuing at",FIRST,
              "elapsed",round(monotonic()-start,2),flush=True)
        while end<M:
            if perf and monotonic()-start+max(8,1.8*max(perf[-6:]))>282:
                break
            tick = monotonic()
            for row in pool.map(run,range(end,min(end+3,M))):
                sh,n,n1,n2,c,d = row
                total += n
                ties1 += n1
                ties2 += n2
                fine += c
                largest = max(largest,d)
                digest.update(np.array(row,dtype="<u8").tobytes())
                end = sh+1
            perf.append(monotonic()-tick)
            if len(perf)==1 or len(perf)%16==0:
                print("through U shard",end-1,"trees",total,"within-bin ties",ties1,ties2,
                      "seconds",round(monotonic()-start,2),flush=True)
    assert total==int(sizes[FIRST:end].sum())
    print("U SHARDS [start,end):",(FIRST,end),"verified:",total,"within-bin ties:",ties1,ties2,
          "nonempty refined strata:",fine,"largest:",largest,"index digest:",digest.hexdigest(),
          "cumulative U:",int(sizes[:end].sum()),"U suffix:",int(sizes[end:].sum()),
          "seconds:",round(monotonic()-start,2),flush=True)
    del fp
```
