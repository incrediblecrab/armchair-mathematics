```python
import ctypes as C
import math
import shutil
import subprocess
import tempfile
import time
from functools import lru_cache

import numpy as np
from sympy import isprime

start = time.monotonic()

# Evaluate on exact finite-field Fourier grids. Normalize the first r columns
# to the identity: each requested minor then needs at most a 4-by-4 cofactor,
# since q replacement columns cost at least q^2 boxes. Share these cofactors.
src = r"""
#include <algorithm>
#include <cstdint>
#include <vector>
using U=uint32_t;
using V=std::vector<U>;
struct F {
    U p, ni, one;
    int r,X,A,N,first;
    V g,wx,wa,undo;
    std::vector<int> loc;
    U add(U x,U y) const { U z=x+y; return z>=p?z-p:z; }
    U sub(U x,U y) const { return x>=y?x-y:x+p-y; }
    U mul(U x,U y) const {
        uint64_t t=uint64_t(x)*y;
        U m=U(t)*ni;
        U z=(t+uint64_t(m)*p)>>32;
        return z>=p?z-p:z;
    }
    U enc(U x) const { return (uint64_t(x)<<32)%p; }
    U powr(U a,U k) const {
        U b=one;
        while(k){if(k&1)b=mul(a,b);a=mul(a,a);k>>=1;}
        return b;
    }
    V powers(U a,int n) const {
        V z(n,one);
        for(int i=1;i<n;i++)z[i]=mul(z[i-1],a);
        return z;
    }
    int rev(int i,int n) const {
        int v=0;
        for(;n>1;n>>=1,i>>=1)v=2*v+(i&1);
        return v;
    }
    bool setup(U prime,U root,int rank,int nx,int na,U xs,U as) {
        p=prime;r=rank;X=nx;A=na;N=X*A;first=2+24*r;
        U inv=1;for(int z=0;z<5;z++)inv*=2-p*inv;ni=-inv;one=enc(1);
        int L=std::max(X,A);
        U rx=powr(enc(root),L/X),ra=powr(enc(root),L/A);
        V xx=powers(rx,X),aa=powers(ra,A);
        wx=powers(powr(rx,p-2),X);wa=powers(powr(ra,p-2),A);
        V ux=powers(powr(enc(xs),p-2),X),ua=powers(powr(enc(as),p-2),A);
        U norm=powr(enc(N),p-2);
        loc.resize(N);undo.resize(N);
        for(int i=0;i<X;i++)for(int j=0;j<A;j++){
            loc[i*A+j]=rev(i,X)*A+rev(j,A);
            undo[i*A+j]=mul(mul(norm,ux[i]),mul(ua[j],1));
        }
        g.resize(first*N);
        for(int v=0;v<N;v++){
            U x=mul(enc(xs),xx[v/A]),a=mul(enc(as),aa[v%A]);
            U pm[45],qm[45],mat[8][32];
            pm[0]=one;
            for(int n=1;n<=2*r-2+24;n++){
                U t=one,hlin=add(x,enc(n)),step=sub(a,one);
                for(int h=1;h<n;h++){hlin=add(hlin,step);t=mul(t,hlin);}
                qm[n]=t;pm[n]=mul(t,x);
            }
            for(int i=0;i<r;i++)for(int j=0;j<r+24;j++)
                mat[i][j]=(j?qm[i+j]:pm[i]);
            U det=one;
            for(int k=0;k<r;k++){
                U pivot=mat[k][k];if(!pivot)return false;
                det=mul(det,pivot);
                U invp=powr(pivot,p-2);
                for(int j=k+1;j<r+24;j++)mat[k][j]=mul(mat[k][j],invp);
                for(int i=0;i<r;i++)if(i!=k){
                    U h=mat[i][k];
                    for(int j=k+1;j<r+24;j++)
                        mat[i][j]=sub(mat[i][j],mul(h,mat[k][j]));
                }
            }
            g[v]=det;g[(first-1)*N+v]=one;
            for(int i=0;i<r;i++)for(int j=0;j<24;j++)
                g[(1+24*i+j)*N+v]=mat[i][r+j];
        }
        return true;
    }
    void inverse(V &v) const {
        for(int h=A/2;h;h/=2){
            int s=A/(2*h);
            for(int k=0;k<N;k+=2*h)for(int j=0;j<h;j++){
                U a=v[k+j],b=v[k+j+h];
                v[k+j]=add(a,b);v[k+j+h]=mul(sub(a,b),wa[j*s]);
            }
        }
        for(int h=X/2;h;h/=2){
            int s=X/(2*h);
            for(int k=0;k<X;k+=2*h)for(int i=0;i<h;i++){
                U w=wx[i*s];int u=(k+i)*A,vv=u+h*A;
                for(int j=0;j<A;j++){
                    U a=v[u+j],b=v[vv+j];
                    v[u+j]=add(a,b);v[vv+j]=mul(sub(a,b),w);
                }
            }
        }
    }
    void batch(const int* nodes,int nn,const int* jobs,int nj,U *out) {
        std::vector<V> extra(nn);
        std::vector<const U*> t(first+nn);
        for(int i=0;i<first;i++)t[i]=g.data()+i*N;
        for(int i=0;i<nn;i++,nodes+=9){
            int q=nodes[0];
            extra[i].resize(N);U *dst=extra[i].data();t[first+i]=dst;
            for(int h=0;h<q;h++){
                auto l=t[nodes[1+2*h]],rr=t[nodes[2+2*h]];
                if((q-1-h)&1){
                    for(int z=0;z<N;z++)dst[z]=sub(dst[z],mul(l[z],rr[z]));
                }else{
                    for(int z=0;z<N;z++)dst[z]=add(dst[z],mul(l[z],rr[z]));
                }
            }
        }
        V v(N);
        for(int m=0;m<nj;m++,jobs+=3){
            auto u=t[jobs[0]];int T=jobs[2];
            if(jobs[1])for(int j=0;j<N;j++)v[j]=sub(0,mul(g[j],u[j]));
            else for(int j=0;j<N;j++)v[j]=mul(g[j],u[j]);
            inverse(v);
            for(int i=0;i<=T;i++)for(int a=0;a<=T-i;a++){
                if(i>=X)*out++=0;
                else {int z=i*A+a;*out++=mul(v[loc[z]],undo[z]);}
            }
        }
    }
};
extern "C" void* make(U p,U root,int r,int nx,int na,U xs,U as){
    F *f=new F();
    if(f->setup(p,root,r,nx,na,xs,as))return f;
    delete f;return nullptr;
}
extern "C" void drop(F* f){delete f;}
extern "C" void batch(F* f,int* nodes,int nn,int* jobs,int nj,U* out){
    f->batch(nodes,nn,jobs,nj,out);
}
extern "C" void garner(F* f,U* digits,int k,int n,const U* primes){
    if(!k)return;
    V v(digits+(k-1)*n,digits+k*n);
    U prod=f->one;
    for(int i=0;i<k;i++)prod=f->mul(prod,f->enc(primes[i]));
    U inv=f->powr(prod,f->p-2);
    for(int i=k-2;i>=0;i--){
        U m=f->enc(primes[i]);
        for(int j=0;j<n;j++)v[j]=f->add(digits[i*n+j],f->mul(v[j],m));
    }
    for(int j=0;j<n;j++)
        digits[k*n+j]=f->mul(f->sub(digits[k*n+j],v[j]),inv);
}
"""

def parts(n, r, cap):
    if not r:
        if n == 0:
            yield ()
        return
    for v in range(min(n, cap), (n+r-1)//r-1, -1):
        for tail in parts(n-v, r-1, v):
            yield (v,) + tail

def grid_width(r, top):
    # Replace row k by sum_i (-1)^(k-i) binom(k,i) x^(k-i) row_i.
    # Check its ceil(k/2) leading cancellations directly from (8.1).
    H = (r-1+1)//2
    P = []
    for n in range(2*r-2+25):
        t = [[0]*(H+1) for _ in range(H+1)]
        t[0][0] = 1
        for h in range(1,n):
            for d in range(H,0,-1):
                for a in range(d+1):
                    t[d][a] += (n-h)*t[d-1][a] + (h*t[d-1][a-1] if a else 0)
        P.append(t)
    losses = [(k+1)//2 for k in range(r)]
    for k,loss in enumerate(losses):
        for j in range(r+24):
            for h in range(loss):
                for a in range(h+1):
                    assert sum((-1)**(k-i)*math.comb(k,i)*P[i+j][h][a]
                               for i in range(k+1)) == 0
    T = top-r+1
    return 1 << (T-sum(losses)).bit_length(), 1 << T.bit_length()

def direct_negative(r, K, exponents, bound):
    x,a,b = exponents
    S = sum(range(r))+sum(K)
    assert x+a+b == S
    sh = (4*bound+1).bit_length()
    sx = sh*(S+1)
    P = [1]
    for n in range(1,K[-1]+r):
        val = 1 << sx
        for h in range(1,n):
            val = (val << sx) + h*(val << sh) + (n-h)*val
        P.append(val)
    @lru_cache(None)
    def det(cols):
        if not cols:
            return 1
        i = len(cols)-1
        return sum((-1)**(i+h)*P[i+j]*det(cols[:h]+cols[h+1:])
                   for h,j in enumerate(cols))
    shift = sh*((S+1)*x+a)
    val = det(K)
    q = (val + ((1 << (shift-1)) if shift else 0)) >> shift
    return ((q + (1 << (sh-1))) % (1 << sh)) - (1 << (sh-1))

def scan(lib,r,lo,hi,control=False):
    R = r*(r-1)//2
    groups = {d:[tuple(i+z for i,z in enumerate(reversed(nu)))
                 for nu in parts(d,r,d)] for d in range(lo,hi+1)}
    if control:
        groups = {24:[(0,1,2,27)]}
    top = 2*R+hi
    nx,na = grid_width(r,top)
    mass = [1]+[(n+1)**(n-1) for n in range(1,2*r-2+25)]
    assert all(mass[n]**2 <= mass[n-1]*mass[n+1] for n in range(1,len(mass)-1))
    bound = math.factorial(r)*max(math.prod(mass[i+j] for i,j in enumerate(K))
                                  for group in groups.values() for K in group)
    L = max(nx,na)
    primes = []
    prod = 1
    p = (1<<29)+1
    while prod <= 4*bound:
        while not isprime(p):
            p += L
        assert p < (1 << 30)
        primes.append(p)
        prod *= p
        p += L
    ps = np.asarray(primes,dtype=np.uint32)
    fields = []
    count = pos = total = holes = 0
    try:
        for p in primes:
            u = 2
            while pow(u,(p-1)//2,p) == 1:
                u += 1
            root = pow(u,(p-1)//L,p)
            for s in range(2,100):
                f = lib.make(p,root,r,nx,na,s,3*s+1)
                if f:
                    break
            assert f
            fields.append(f)
        print("grid",r,nx,na,"CRT primes",len(fields),flush=True)
        for d,group in groups.items():
            S = 2*R+d
            for batch_start in range(0,len(group),48):
                if time.monotonic()-start > 267:
                    print("PAUSE",r,"last complete size",d-1,"current size offset",
                          batch_start,"run counts",count,pos,total-pos,holes,flush=True)
                    return False
                Ks = group[batch_start:batch_start+48]
                nodes, jobs, offsets = [], [], [0]
                @lru_cache(None)
                def node(rows,cols):
                    q = len(cols)
                    if q == 0:
                        return 1+24*r
                    if q == 1:
                        return 1+24*rows[0]+cols[0]
                    item = [q]
                    for h,i in enumerate(rows):
                        item.extend((node(rows[:h]+rows[h+1:],cols[:-1]),
                                     1+24*i+cols[-1]))
                    idx = 2+24*r+len(nodes)
                    nodes.append(item+[0]*(9-len(item)))
                    return idx
                for K in Ks:
                    kept = tuple(j for j in K if j<r)
                    missing = tuple(i for i in range(r) if i not in kept)
                    extra = tuple(j-r for j in K if j>=r)
                    assert len(extra)<=4
                    parity = (sum(kept)+len(kept)*(len(kept)-1)//2)%2
                    T = S-r+(K[0]==0)
                    jobs.append((node(missing,extra),parity,T))
                    offsets.append(offsets[-1]+math.comb(T+2,2))
                node.cache_clear()
                nd = np.asarray(nodes,dtype=np.int32)
                jb = np.asarray(jobs,dtype=np.int32)
                hist = np.empty((len(fields),offsets[-1]),np.uint32)
                for k,f in enumerate(fields):
                    lib.batch(f,nd.ctypes.data,len(nodes),jb.ctypes.data,len(jobs),
                              hist[k].ctypes.data)
                    lib.garner(f,hist.ctypes.data,k,offsets[-1],ps.ctypes.data)
                nz = np.any(hist,axis=0)
                bad = np.flatnonzero(hist[-1] > primes[-1]//2)
                if len(bad):
                    from bisect import bisect_right
                    k = int(bad[0])
                    m = bisect_right(offsets,k)-1
                    local,T = k-offsets[m],jobs[m][2]
                    ux = 0
                    while local > T-ux:
                        local -= T-ux+1
                        ux += 1
                    exps = (S-T+ux,local,T-ux-local)
                    c = 0
                    for i in reversed(range(len(fields))):
                        c = c*primes[i]+int(hist[i,k])
                    c -= prod
                    assert direct_negative(r,Ks[m],exps,bound) == c < 0
                    print("VERIFIED NEGATIVE",tuple(range(r)),Ks[m],exps,c,flush=True)
                    return False
                for m,K in enumerate(Ks):
                    T = jobs[m][2]
                    supp = nz[offsets[m]:offsets[m+1]]
                    upto = sum(T-i+1 for i in range(T-R+1))
                    assert not supp[upto:].any()
                    npos = np.count_nonzero(supp)
                    holes += upto-npos
                    pos += npos
                    total += math.comb(S+2,2)
                    count += 1
                    if d==24 and K[-1]==r-1+24:
                        x,a = r+3,(S-r-3)//4
                        ux = x-(S-T)
                        k = offsets[m]+ux*(T+1)-ux*(ux-1)//2+a
                        c = 0
                        for i in reversed(range(len(fields))):
                            c = c*primes[i]+int(hist[i,k])
                        if control:
                            assert c == 15081094394829688506133793237895423483840
                        print("sample",r,K,(x,a,S-x-a),c,flush=True)
            if d in (12,18,22,23,24):
                print("through",r,d,"counts in this run",count,pos,total-pos,holes,
                      "seconds",round(time.monotonic()-start,1),flush=True)
        return True
    finally:
        for f in fields:
            lib.drop(f)

with tempfile.TemporaryDirectory() as tmp:
    so = tmp+"/flag.so"
    subprocess.run([shutil.which("c++") or "g++","-x","c++","-std=c++14","-O3",
                    "-march=native","-shared","-fPIC","-o",so,"-"],
                   input=src,text=True,check=True)
    lib = C.CDLL(so)
    I,U,V = C.c_int,C.c_uint32,C.c_void_p
    lib.make.argtypes,lib.make.restype = [U,U,I,I,I,U,U],V
    lib.drop.argtypes,lib.drop.restype = [V],None
    lib.batch.argtypes,lib.batch.restype = [V,V,I,V,I,V],None
    lib.garner.argtypes,lib.garner.restype = [V,V,I,I,V],None
    if scan(lib,4,24,24,True) and scan(lib,7,23,24):
        scan(lib,8,0,24)
```
